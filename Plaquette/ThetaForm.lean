module

public import Plaquette.Spectral
public import Plaquette.WindTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coercivity for a finite real quadratic form in arbitrary coordinates. The inverse will be specified by its action. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I]

abbrev V (I : Type) := I → ℝ
abbrev ZV (I : Type) := I → ℤ

def q (A : Sq I) (x : V I) := x ⬝ᵥ (A *ᵥ x)
def z (k : ZV I) : V I := fun i => k i

def Nice (A : Sq I) := A.IsSymm ∧ ∀ x : V I, x ≠ 0 → 0 < q A x
def Inverts (A B : Sq I) := ∀ x : V I, A *ᵥ (B *ᵥ x) = x

variable {A B : Sq I}
theorem Nice.eigen [DecidableEq I] (ha : Nice A) (i : I) : 0 < level ha.1 i := by
  have hn : mode ha.1 i ≠ 0 := by
    intro he
    have h := mode_norm ha.1 i
    rw [he,zero_dotProduct] at h
    exact zero_ne_one h
  have hh := ha.2 _ hn
  rw [q,mode_eigen,dotProduct_smul,smul_eq_mul,mode_norm,mul_one] at hh
  exact hh

theorem Nice.bound (ha : Nice A) : ∃ r : ℝ, 0 < r ∧ ∀ x, r * (x ⬝ᵥ x) ≤ q A x := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact ⟨1,zero_lt_one,fun x => by simp [dotProduct,q]⟩
  | inr h =>
    obtain ⟨i,_,hi⟩ := exists_min_image univ (level ha.1) univ_nonempty
    refine ⟨level ha.1 i,ha.eigen i, fun x => ?_⟩
    let U := Q ha.1
    have he (x y : V I) : x ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) := by
      rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,unitR,one_mulVec]
    rw [q,he x x,he x (A *ᵥ x)]
    unfold dotProduct
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    change level ha.1 i * ((mode ha.1 j ⬝ᵥ x) * (mode ha.1 j ⬝ᵥ x)) ≤
      (mode ha.1 j ⬝ᵥ x) * (mode ha.1 j ⬝ᵥ (A *ᵥ x))
    rw [dotProduct_mulVec,← mulVec_transpose,ha.1.eq,mode_eigen,smul_dotProduct,smul_eq_mul,
      mul_left_comm (mode ha.1 j ⬝ᵥ x)]
    exact mul_le_mul_of_nonneg_right (hi j (mem_univ _)) (mul_self_nonneg _)

theorem Nice.inj (ha : Nice A) {x y : V I} (h : A *ᵥ x = A *ᵥ y) : x = y := by
  by_contra he
  have hh := ha.2 (x-y) (sub_ne_zero.mpr he)
  rw [q,mulVec_sub,h,sub_self,dotProduct_zero] at hh
  exact lt_irrefl _ hh

theorem Nice.inv (ha : Nice A) (hb : Inverts A B) : Nice B := by
  classical
  constructor
  · have hi (x : V I) := ha.inj (x:=B *ᵥ (A *ᵥ x)) (y:=x) (hb _)
    apply Matrix.ext_of_mulVec_single
    intro i
    have h : B*A = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec,hi,one_mulVec]
    have hh := congrArg Matrix.transpose h
    rw [transpose_mul,ha.1.eq,transpose_one] at hh
    apply ha.inj
    rw [mulVec_mulVec,hh,one_mulVec,hb]
  intro x hx
  have hn : B *ᵥ x ≠ 0 := fun he => hx ((hb x).symm.trans (by rw [he,mulVec_zero]))
  have h := ha.2 _ hn
  rw [q,hb,dotProduct_comm] at h
  exact h

end Jacobi
end Plaquette
