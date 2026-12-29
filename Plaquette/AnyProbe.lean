module

public import Plaquette.VeilMob
public import Plaquette.PaintedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Suppress arbitrary marked sets with a cost per edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

theorem cost_empty (hb : 0 ≤ b) {y : ℝ} (hy : y ≤ ceiling r m q b) (A : Finset (Bond n)) :
    (vertices A).card * (Fintype.card (Face r m) * y) ≤ A.card * cost r m q b := by
  have hv : (vertices A).card ≤ 2 * A.card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  have hv' : ((vertices A).card : ℝ) ≤ 2 * A.card := by exact_mod_cast hv
  have hc := ceiling_nn r m q hb
  unfold cost
  refine le_trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity))
    (by positivity)).trans (mul_le_mul_of_nonneg_right hv' (by positivity))) ?_
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) hc]

theorem Physical.any [Nonempty (Labels n r m)] {B : Sq (Labels n r m)} (hB : Quiet C.p B)
    (h : Physical C q U d g lam (Local.potential l U d g γ)) (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (A : Finset (Bond n)) :
    ‖mob (fun u => C.seen u β B) A‖ ≤
      2 * (τ/4)^A.card * (exp ((-β) • C.base ∅)).trace := by
  have hb₀ := (mul_nonneg hβ (sq_nonneg _)).trans hb
  have hr := radius_gt r m q hb₀ ht ht'
  have hh := small hl hlam hγ hg hg' hb₀ ht ht'
  have hp := exp_trace_pos ((C.base_symm ∅).smul (-β))
  have hc := common_cost hl r m q hlam hγ hg (le_min_iff.mp hg').1 hβ hb
  have hx : probe (fun u => C.seen u β B) A ∅ = mob (fun u => C.seen u β B) A := by
    exact mob_congr fun t _ => by rw [show ∅ ∆ t = t from bot_symmDiff t]
  rw [← hx,← C.seen_color _ _ _ hB,← radius_eq A.card (cost r m q b) _ ht]
  refine diffAt_bound (C.seen_holo ∅ A β B) hr A 0 ?_
  intro w hw _
  refine (h.paid hB.bound hl hβ hr hh ∅ A w hw).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp.le) (by norm_num))
  exact cost_empty hb₀ hc.2 A

end Odd
end Plaquette
