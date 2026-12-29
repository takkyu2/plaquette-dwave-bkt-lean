module

public import Plaquette.WatchStatic
public import Plaquette.TideSchedule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Short-time average on an arbitrarily long physical circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Time
open Crystal.Light (vol vol_pos)
variable {w : ℝ} (hm : Mesh m δ) (h : Tide.Budget n d (Optic.unit m δ) g β R K w)
include hm h

theorem contact (hg : 0 < g) (hi : g ≤ 1/10^1000) :
    (4*(m:ℝ))^6 ≤ (1/10^20)*K := by
  let r := 160*K*Optic.unit m δ
  have hr : r / Optic.unit m δ = 160*K := mul_div_cancel_right₀ _ hm.upos.ne'
  have ht : Window K m δ r := by
    have he : (10:ℝ)^20 ≤ K := by exact_mod_cast h.many
    exact ⟨hm,h.pos,by linarith only [hr,he],hr.le⟩
  have hc : 1 ≤ r*g^2 := by unfold r; linarith only [h.atLeast]
  exact (le_mul_of_one_le_left (by positivity) hc).trans (ht.contact hg hi)

theorem lower [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : 1 ≤ β*g^2)
    (ho : 0.0009*vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y) :
    0.0007 ≤ formOf (Light.full (A.readings (F.total g) β δ m K)) (spread n d) := by
  have hi' := (ArrayData.relax_more hi).trans (by norm_num : ((1:ℝ)/10^120)^4 ≤ 10^(-60:ℤ))
  have ht := hm.upos
  have hp := vol_pos n d
  have hs := mean_min ((F.total_sym g).smul (Optic.unit m δ)) h.pos
    (div_pos hb ht) (mix_tr (spread n d) (A.adjust_sym g))
  rw [A.rescale F _ _ ht,double,lie_scale,lie_smul,map_smul,smul_eq_mul,← double] at hs
  have hd := spread_double A F hg hi' hb hc
  have hiK : Interior K m δ β := ⟨hm,h.pos,h.interior⟩
  have he := mean_inside hiK A F hg hi (contact hm h hg hi) (spread n d)
  rw [spread_mass] at he
  have hx : 80*K/6*(Optic.unit m δ*(10^8*g^2 / vol n d)) ≤ 0.00014 := by
    have hu : K*Optic.unit m δ*g^2 ≤ vol n d / 10^13 := h.atMost
    field_simp
    linarith only [hu,hp]
  linarith only [hs,hx,static A F hg hi' hb ho,(abs_le.mp he).1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ht.le)
      (show 0 ≤ 80*(K:ℝ)/6 by positivity)]

end Mol.Dimer.Fold.Frost
end Plaquette
