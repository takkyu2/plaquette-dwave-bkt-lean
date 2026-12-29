module

public import Plaquette.GroveSkew
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orthogonal pair deletions commute with each other and with the other adjoints. -/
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

variable {A B X Y : Sq κ} {f : J → Bool → Signal C α} {l : List α} {d : ℝ}

omit [DecidableEq κ] in
theorem anticomm_pair (ha : anti A X = 0) (hb : anti B X = 0) : Commute (A*B) X := by
  change A*B*X = X*(A*B)
  rw [mul_assoc,eq_neg_of_add_eq_zero_left hb,mul_neg,← mul_assoc,
    eq_neg_of_add_eq_zero_left ha,neg_mul,neg_neg,mul_assoc]

theorem commute_pair (l : List α) (n : ℕ) (f h : Bool → Signal C α) :
    Commute (pairOp l n f) (pairOp l n h) := by
  have he (b : Bool) : Commute (pairOp l n f) (linear l n (h b)) :=
    anticomm_pair (remove_same ..) (remove_same ..)
  exact (he false).mul_right (he true)

variable (hs : Signals l f d)
include hs
omit [Fintype J]

theorem two_size {n : ℕ} (hn : 0 < n) (j : J) : ‖liftR (pairOp l n (f j))‖ ≤ d := by
  have he := hs.orthogonal hn
  have hx := signal_size _ _ _ hs.nonneg (he.left j)
  have hy := signal_size _ _ _ hs.nonneg (he.right j)
  rw [pairOp,liftR_mul]
  refine (norm_mul_le _ _).trans ?_
  nlinarith only [hx,hy,sq_nonneg (‖liftR (linear l n (f j false))‖ - ‖liftR (linear l n (f j true))‖)]

theorem two_pass {n : ℕ} (hn : 0 < n) {i j : J} (hne : i ≠ j) :
    Commute (pairOp l n (f i))ᵀ (pairOp l n (f j)) :=
  (sub_eq_zero.mp ((hs.orthogonal hn).distinct j i hne.symm)).symm

end Grove
end Surface
end Plaquette
