module

public import Plaquette.DimerLocalPair
public import Plaquette.AuroraScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Replace only the second field at the thermal midpoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Mol.Cellar Crystal Mirror
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
open Time Optic Crystal.Light.Aurora
variable (A : ArrayData κ n d) [Nonempty κ] (F : A.net.Transfer) {g δ β : ℝ} {m N : ℕ}

theorem replace_center (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hm : Optic.Mesh m δ) (hb : 10000*Optic.unit m δ ≤ β) (x y : Grid n d) :
    let H := Optic.unit m δ • F.total g
    let u := β/Optic.unit m δ
    let B := A.exposure (F.total g) m δ
    |Light.joint H u (u/2) B (A.adjust g) x y - Light.joint H u (u/2) B B x y| ≤ 1/10^10 := by
  let s := Optic.unit m δ
  let t := (β/s/2)*s
  have ht : t = β/2 := by
    unfold t s; rw [div_right_comm,div_mul_cancel₀ _ hm.upos.ne']
  have he : Optic.length m δ = 80*s := by unfold s Optic.unit; ring
  have hp : 0 < s := hm.upos
  change 10000*s ≤ β at hb
  have hs := held_of_block (A.pairShot_cost (H:=F.total g) hm x)
  have hx := hs.bound (A.exposure_replace F hg hi hm y) (F.total_sym g) (β:=β) (t:=t)
    (by change _ + 2088*s ≤ _;linarith only [ht,he,hp,hb])
    (by change _ + 2088*s ≤ _;linarith only [ht,he,hp,hb])
  have hy := hs.bound (Held.instant (A.adjust_error hg y)) (F.total_sym g) (β:=β) (t:=t)
    (by linarith only [ht,he,hp,hb]) (by linarith only [ht,he,hp,hb])
  dsimp only [Light.joint]
  rw [pair_scale _ _ _ hm.upos,pair_scale _ _ _ hm.upos]
  unfold t s at hx hy
  simp only [exposure,Time.pair,Matrix.mul_sub,trace_sub,sub_div,abs_le] at hx hy ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hi]

end ArrayData
end Mol.Dimer
end Plaquette
