module

public import Plaquette.Signed
import Mathlib.Tactic.Ring

/-! Transport a full eigen-equation through a signed permutation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

variable {τ : Type} [Fintype τ] [DecidableEq τ] (s : Signed κ τ) {H : Sq τ} {a : ℝ}

omit [DecidableEq κ] [DecidableEq τ] [Fintype κ] [Fintype τ] in
theorem onto : Function.Bijective s.pull := by
  constructor
  · intro x y he
    funext i
    obtain ⟨j,rfl⟩ := s.perm.surjective i
    have h := congrFun he j
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (s.sq j)) h
  · intro x
    refine ⟨fun i => s.phase (s.perm.symm i) * x (s.perm.symm i),?_⟩
    funext i
    simp only [Signed.pull,s.perm.symm_apply_apply,← mul_assoc,s.sq,one_mul]

omit [DecidableEq κ] [DecidableEq τ] [Fintype κ] [Fintype τ] in
theorem pull_scale (x : τ → ℝ) (c : ℝ) : s.pull (c • x) = c • s.pull x := by
  funext i
  simp only [Signed.pull,Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq κ] [DecidableEq τ] [Fintype κ] [Fintype τ] in
theorem pull_zero (x : τ → ℝ) : s.pull x = 0 ↔ x = 0 := by
  have h : s.pull 0 = 0 := by ext; simp [Signed.pull]
  rw [← h]
  exact (onto s).1.eq_iff

theorem pull_mul (A : Sq κ) (x : τ → ℝ) : s.pull (s.push A *ᵥ x) = A *ᵥ s.pull x := by
  funext i
  change s.phase i * (s.conjugate A *ᵥ x) (s.perm i) = _
  simp only [mulVec,dotProduct,Signed.pull]
  rw [← Equiv.sum_comp s.perm,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [s.entry,← mul_assoc,← mul_assoc,← mul_assoc,s.sq,one_mul]
  ring

theorem shift_pull (hp : s.push A = -(H + a • 1)) (x : τ → ℝ) (u : ℝ) :
    H *ᵥ x = u • x ↔ A *ᵥ s.pull x = (-(u+a)) • s.pull x := by
  rw [← pull_mul,hp,← pull_scale,(onto s).1.eq_iff,neg_mulVec,add_mulVec,smul_mulVec,
    one_mulVec,neg_smul,add_smul,neg_inj,add_left_inj]

theorem pull_symm (hp : s.push A = -(H + a • 1)) (h : H.IsSymm) : A.IsSymm := by
  apply s.injective
  change s.push Aᵀ = s.push A
  rw [s.push_transpose,hp,transpose_neg,transpose_add,h.eq,transpose_smul,transpose_one]

end Cedar
end Plaquette
