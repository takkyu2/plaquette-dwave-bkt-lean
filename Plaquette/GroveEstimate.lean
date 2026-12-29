module

public import Plaquette.GroveCommute
public import Plaquette.GroveSchwarz
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orthogonal channels pay the sum of their squared complex coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

theorem chain_bound [Nonempty κ] {A : J → CM κ} {x y : Fock J → κ → ℂ}
    (hc : ∀ i j, i ≠ j → Commute (A i) (A j))
    (hd : ∀ i j, i ≠ j → Commute (A i)ᴴ (A j))
    (hx : ∀ i s, i ∉ s → x (insert i s) = (1+A i) *ᵥ x s)
    (hy : ∀ i s, i ∉ s → y (insert i s) = (1-A i) *ᵥ y s)
    {E : ℝ} (he : (∑ i, ‖A i‖^2) ≤ E) :
    ‖x univ ⬝ᵥ star (y univ)‖^2 ≤
      Real.exp (6*E) * ‖x ∅ ⬝ᵥ star (x ∅)‖ * ‖y ∅ ⬝ᵥ star (y ∅)‖ := by
  obtain ⟨B,hb,hu⟩ := chain hc hd hx hy univ 1 (fun _ _ => Commute.one_left _)
  rw [one_mulVec] at hu
  rw [hu]
  rw [norm_one,one_mul] at hb
  refine (bilinear _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem dye {X Y : Sq κ} (c r : ℂ) (h : Commute X Y) :
    Commute (c • liftR X) (r • liftR Y) := by
  apply Commute.smul_left
  apply Commute.smul_right
  exact (liftR_mul X Y).symm.trans ((congrArg liftR h.eq).trans (liftR_mul _ _))

theorem signals_cost {l : List α} {f : J → Bool → Signal C α} {d : ℝ}
    (hs : Signals l f d) {n : ℕ} (hn : 0 < n) (w : J → ℂ) :
    (∑ i, ‖w i • liftR (pairOp l n (f i))‖ ^ 2) ≤ ∑ i, ‖w i‖^2 * d^2 := by
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (two_size hs hn _) 2)
    (sq_nonneg _)

end Grove
end Surface
end Plaquette
