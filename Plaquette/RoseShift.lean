module

public import Plaquette.RoseInside
public import Plaquette.GroveCommute
public import Plaquette.GroveSchwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The weighted commutator is a sum over coincident labels only. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {E κ C α : Type} [Fintype κ] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {l : List α} {f : E → Bool → Signal C α}
    {q : ℝ} {u v : Line E} {n : ℕ}

def shift (A B : Sq κ) := Bᵀ * A - A * Bᵀ

def press (l : List α) (f : E → Bool → Signal C α) (u : Line E) (n : ℕ) :=
  ∑ i, u i • pairOp l n (f i)

theorem shift_size [DecidableEq κ] (A : Sq κ) :
    ‖liftR (shift A A)‖ ≤ 2 * ‖liftR A‖^2 := by
  have he : liftR (shift A A) = (liftR A)ᴴ * liftR A - liftR A * (liftR A)ᴴ := by
    rw [shift,liftR_star,← liftR_mul,← liftR_mul]
    ext
    simp
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  rw [l2_opNorm_conjTranspose]; ring

theorem shift_expand (h : Signals l f q) (hn : 0 < n) (u v : Line E) :
    shift (press l f u n) (press l f v n) =
      ∑ i, (v i * u i) • shift (pairOp l n (f i)) (pairOp l n (f i)) := by
  rw [shift,press,press,transpose_sum,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,sum_eq_single i]
  · rw [shift,transpose_smul,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,← smul_sub,← smul_sub,smul_smul]
  · intro j _ hji
    rw [transpose_smul]
    exact sub_eq_zero.mpr (((two_pass h hn hji.symm).smul_left (v i)).smul_right (u j)).eq
  · simp

end Rose
end Surface
end Plaquette
