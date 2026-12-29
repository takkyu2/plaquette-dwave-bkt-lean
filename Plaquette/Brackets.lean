module

public import Plaquette.EnergyLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Algebra of the commutator and a finite-dimensional Ward identity.
The real Gibbs exponent is allowed to contain arbitrary interaction terms. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


section
variable {κ : Type} [Fintype κ] (A B C : Sq κ)

theorem lie_flip : lie A B = -lie B A := by rw [lie,lie,neg_sub]

theorem lie_mul : lie A (B*C) = lie A B * C + B * lie A C := by
  simp only [lie,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem lie_tr : (lie A B)ᵀ = -lie Aᵀ Bᵀ := by
  rw [lie,lie,transpose_sub,transpose_mul,transpose_mul,neg_sub]

theorem lie_both : lie (A+B) C = lie A C + lie B C := by
  simp only [lie,add_mul,mul_add]
  abel

theorem lie_diff : lie (A-B) C = lie A C - lie B C := by
  simp only [lie,sub_mul,mul_sub]
  abel

theorem lie_deriv : lie A (lie B C) = lie (lie A B) C + lie B (lie A C) := by
  simp only [lie,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem lie_zero : lie A 0 = 0 := by simp [lie]
theorem zero_lie : lie 0 A = 0 := by simp [lie]

end

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem lie_map (E : Rep κ) (A B : Op Orb) :
    lie (E.atSite A) (E.atSite B) = E.atSite (lie A B) := by rw [lie,lie,map_sub,map_mul,map_mul]

theorem ward {K N : Sq κ} (h : Commute K N) (B : Sq κ) : Gibbs.avg K (lie N B) = 0 := by
  have he : Commute (exp K) N := h.exp_left
  have hz : (exp K * lie N B).trace = 0 := by
    rw [lie,mul_sub,trace_sub,← Matrix.mul_assoc,he.eq,Matrix.mul_assoc,trace_mul_comm,
      Matrix.mul_assoc,sub_self]
  change (exp K * lie N B).trace / _ = _
  rw [hz,zero_div]

theorem Lie_U1 {K N X Y Z W : Sq κ} (h : Commute K N)
    (hx : lie N X = (2:ℝ) • Y) (hw : lie N W = (2:ℝ) • Z) :
    Gibbs.avg K (X*Z) = -Gibbs.avg K (Y*W) := by
  have he := ward h (X*W)
  rw [lie_mul,hx,hw,Matrix.smul_mul,Matrix.mul_smul,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

omit [DecidableEq κ] in
theorem lie_one {I : Type} [Fintype I] {f : I → Sq κ} (i : I) (B : Sq κ)
    (hc : ∀ j, j ≠ i → Commute (f j) B) :
    lie (∑ j, f j) B = lie (f i) B := by
  classical
  rw [lie_first]
  exact sum_eq_single_of_mem i (mem_univ i) fun j _ hj => lie_eq_zero (hc j hj)

end Lattice
end Plaquette
