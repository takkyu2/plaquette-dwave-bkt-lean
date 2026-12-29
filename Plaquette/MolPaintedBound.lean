module

public import Plaquette.MolColorWindow
public import Plaquette.PaintedBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform sign-seam suppression for traces with quiet insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

variable {C : Board (Labels n r m) n} {b₀ : ℝ}

variable {S : ℝ}

namespace Physical
variable [Nonempty (Labels n r m)]
theorem probe_bound {B : Sq (Labels n r m)} (hB : Quiet C.p B)
    (h : Physical C l U d (g*S))
    (hl : Mol.Matches l U d)
    (hs₀ : 0 ≤ S)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m S b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    {A s : Finset (Bond n)} (ha : A.card = side n) (hs : s.card ≤ 5*side n) :
    ‖probe (fun u => C.seen u β B) A s‖ ≤
      2 * (τ/4)^side n * (exp ((-β) • C.base ∅)).trace := by
  have hb₀ := (mul_nonneg hβ (sq_nonneg _)).trans hb
  have hr := radius_gt S r m hb₀ ht ht'
  have hh := small hs₀ hg hg' hb₀ ht ht'
  have hp := exp_trace_pos ((C.base_symm ∅).smul (-β))
  have hc := common_cost S r m hβ hb
  rw [← C.seen_color _ _ _ hB,← radius_eq (side n) (cost r m S b) _ ht]
  rw [← congrArg (fun d : ℕ => (2 / (8 * Real.exp (cost r m S b) / τ))^d) ha]
  refine diffAt_bound (C.seen_holo s A β B) hr A 0 ?_
  intro w hw _
  exact weaken (h.paid hB.bound hl hβ hr hh s A w hw) (h.change_cost hl hβ s) hp.le _
    (cost_count hb₀ hc.1 hc.2 hs ha)

theorem seen_rim {B : Sq (Labels n r m)} (hB : Quiet C.p B)
    (h : Physical C l U d (g*S))
    (hl : Mol.Matches l U d)
    (hs₀ : 0 ≤ S)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m S b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) :
    ‖C.seen (Odd.rim n a) β B - C.seen ∅ β B‖ ≤
      4 * τ^side n * (exp ((-β) • C.base ∅)).trace := by
  have hp := exp_trace_pos ((C.base_symm ∅).smul (-β))
  refine (rim_response (fun s => C.seen s β B) a (M := 2 * (τ/4)^side n *
    (exp ((-β) • C.base ∅)).trace) (by positivity)
    (fun _ _ => h.probe_bound hB hl hs₀ hg hg' hβ hb ht ht')
    (fun x s => C.seen_flip s β hB x)).trans_eq ?_
  have he : 4^side n * (τ/4)^side n = τ^side n := by rw [← mul_pow]; ring
  linear_combination 4 * (exp ((-β) • C.base ∅)).trace * he


theorem rim_bound (h : Physical C l U d (g*S))
    (hl : Mol.Matches l U d)
    (hs₀ : 0 ≤ S)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m S b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) :
    ‖C.value (Odd.rim n a) β - C.value ∅ β‖ ≤
      4 * τ^side n * (exp ((-β) • C.base ∅)).trace := by
  simpa only [Board.seen,mul_one,Board.value] using
    (seen_rim (quiet_id C.p) h hl hs₀ hg hg' hβ hb ht ht' a)

end Physical


end Seam
end Mol
end Plaquette
