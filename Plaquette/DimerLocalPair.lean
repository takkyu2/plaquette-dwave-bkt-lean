module

public import Plaquette.DimerSnapshot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Close the short-time hypothesis of the finite-volume mass bound from the electronic insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Time Optic
variable [Nonempty κ] (F : A.net.Transfer) {g δ β : ℝ} {m : ℕ}

theorem local_pair (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hm : Optic.Mesh m δ) (hb : 10000*Optic.unit m δ ≤ β) (x y : Grid n d) :
    |A.bare (F.avg g β) x y - Light.joint (Optic.unit m δ • F.total g) (β/Optic.unit m δ)
      4176 (A.exposure (F.total g) m δ) (A.adjust g) x y| ≤ 0.00001 := by
  let H := F.total g
  let s := Optic.unit m δ
  let t := 4176*s
  have ht : s = 10^20/80 := by unfold s;rw [Optic.unit,hm.span_eq]
  change 10000*s ≤ β at hb
  have hl : 0 ≤ t := by unfold t;rw [ht];norm_num
  have hu : t ≤ β := by unfold t;linarith only [hb,ht]
  have he := A.near_move F hg hi hl (by unfold t;rw [ht];norm_num) hu x y
  have ha := (A.exposure_replace F hg hi hm x).bound
    (Held.instant (A.adjust_norm hg (hi.trans (by norm_num)) y)) (F.total_sym g)
    (β:=β) (t:=t) (by change 2088*s+0 ≤ _;unfold t;linarith only [ht])
    (by change 2088*s+0 ≤ _;unfold t;linarith only [ht,hb])
  have hc := (Held.instant (H:=H) (A.east_norm x)).bound
    (Held.instant (A.adjust_error hg y)) (F.total_sym g) (t:=t) (β:=β)
    (by linarith only [hl]) (by linarith only [hu])
  have h₁ (X Y Z : Sq κ) :
      Time.pair H β t (X-Y) Z = Time.pair H β t X Z - Time.pair H β t Y Z := by
    simp only [Time.pair,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_div]
  have h₂ (X Y Z : Sq κ) :
      Time.pair H β t X (Y-Z) = Time.pair H β t X Y - Time.pair H β t X Z := by
    simp only [Time.pair,Matrix.mul_sub,trace_sub,sub_div]
  rw [Light.joint,pair_scale _ _ _ hm.upos]
  unfold H at h₁ h₂ hc
  rw [h₁] at ha
  rw [h₂] at hc
  unfold t s at ha he hc
  rw [abs_le] at ha he hc ⊢
  constructor <;> linarith only [ha.1,ha.2,he.1,he.2,hc.1,hc.2,hi]

end ArrayData

end Dimer
end Mol
end Plaquette
