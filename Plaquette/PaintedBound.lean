module

public import Plaquette.ColorWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A charge-one seam changes the partition function by at most 4 τ^L in relative error. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}

variable {τ b γ : ℝ}

theorem weaken {M A B T C : ℝ} (h : M ≤ 2*(Real.exp A * C))
    (hh : C ≤ Real.exp B * T) (hp : 0 ≤ T) (L : ℕ) {D : ℝ} (hk : A+B ≤ L*D) :
    M ≤ 2 * (Real.exp (L*D) * T) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk) hp

theorem radius_eq (L : ℕ) (D T : ℝ) (ht : 0 < τ) :
    (2 / (8 * Real.exp D / τ))^L * (2 * (Real.exp (L*D) * T)) =
      2 * (τ/4)^L * T := by
  rw [Real.exp_nat_mul]
  have he : (2 / (8 * Real.exp D / τ)) * Real.exp D = τ/4 := by
    have := Real.exp_pos D
    field_simp
    ring
  rw [← he,mul_pow]
  ring

namespace Physical
variable [Nonempty (Labels n r m)]
theorem probe_bound {B : Sq (Labels n r m)} (hB : Quiet C.p B)
    (h : Physical C q U d g lam (Local.potential l U d g γ))
    (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    {A s : Finset (Bond n)} (ha : A.card = side n) (hs : s.card ≤ 5*side n) :
    ‖probe (fun u => C.seen u β B) A s‖ ≤
      2 * (τ/4)^side n * (exp ((-β) • C.base ∅)).trace := by
  have hb₀ := (mul_nonneg hβ (sq_nonneg _)).trans hb
  have hr := radius_gt r m q hb₀ ht ht'
  have hh := small hl hlam hγ hg hg' hb₀ ht ht'
  have hp := exp_trace_pos ((C.base_symm ∅).smul (-β))
  have hc := common_cost hl r m q hlam hγ hg (le_min_iff.mp hg').1 hβ hb
  rw [← C.seen_color _ _ _ hB,← radius_eq (side n) (cost r m q b) _ ht]
  rw [← congrArg (fun d : ℕ => (2 / (8 * Real.exp (cost r m q b) / τ))^d) ha]
  refine diffAt_bound (C.seen_holo s A β B) hr A 0 ?_
  intro w hw _
  exact weaken (h.paid hB.bound hl hβ hr hh s A w hw) (h.change_cost hl hβ s) hp.le _
    (cost_count hb₀ hc.1 hc.2 hs ha)

theorem seen_rim {B : Sq (Labels n r m)} (hB : Quiet C.p B)
    (h : Physical C q U d g lam (Local.potential l U d g γ))
    (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) :
    ‖C.seen (rim n a) β B - C.seen ∅ β B‖ ≤
      4 * τ^side n * (exp ((-β) • C.base ∅)).trace := by
  have hp := exp_trace_pos ((C.base_symm ∅).smul (-β))
  refine (rim_response (fun s => C.seen s β B) a (M := 2 * (τ/4)^side n *
    (exp ((-β) • C.base ∅)).trace) (by positivity)
    (fun _ _ => h.probe_bound hB hl hlam hγ hg hg' hβ hb ht ht')
    (fun x s => C.seen_flip s β hB x)).trans_eq ?_
  have he : 4^side n * (τ/4)^side n = τ^side n := by rw [← mul_pow]; ring
  linear_combination 4 * (exp ((-β) • C.base ∅)).trace * he


theorem rim_bound (h : Physical C q U d g lam (Local.potential l U d g γ))
    (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) :
    ‖C.value (rim n a) β - C.value ∅ β‖ ≤
      4 * τ^side n * (exp ((-β) • C.base ∅)).trace := by
  simpa only [Board.seen,mul_one,Board.value] using
    (seen_rim (quiet_id C.p) h hl hlam hγ hg hg' hβ hb ht ht' a)

end Physical
end Odd
end Plaquette
