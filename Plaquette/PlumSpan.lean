module

public import Plaquette.Plum

/-! Inverting a finite real mixing of creation operators. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

variable {J : Type} [Fintype J] [DecidableEq J]

theorem recover {B : Sq J} (hb : B.PosDef) (V : J → Op I)
    (h : ∀ j, Both S (∑ k, B j k • V k)) (i : J) : Both S (V i) := by
  have hh : Both S (∑ j, B⁻¹ i j • (∑ k, B j k • V k)) :=
    Both.sum fun j _ => (h j).scale _
  simp only [Finset.smul_sum,smul_smul] at hh
  rw [sum_comm] at hh
  have he : B⁻¹ * B = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hb.isUnit)
  simpa only [← Finset.sum_smul,← Matrix.mul_apply,he,Matrix.one_apply,ite_smul,one_smul,
    zero_smul,sum_ite_eq,mem_univ,ite_true] using hh

variable {P : Type} [Fintype P]

def gram (v : P → J → ℝ) (u : P → ℝ) : Sq J :=
  ∑ k, u k • vecMulVec (v k) (v k)

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
theorem apply_gram (v : P → J → ℝ) (u : P → ℝ) (i : J) (V : J → Op I) :
    ∑ j, gram v u i j • V j = ∑ k, u k • v k i • (∑ j, v k j • V j) := by
  simp only [gram,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

omit [DecidableEq J] in
theorem quadratic (v : P → J → ℝ) (u : P → ℝ) (x : J → ℝ) :
    x ⬝ᵥ gram v u *ᵥ x = ∑ k, u k * (v k ⬝ᵥ x)^2 := by
  simp only [gram,sum_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_sum,dotProduct_smul,
    smul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  simp [dotProduct_comm x (v k),sq]

theorem definite {v : P → J → ℝ} {u : P → ℝ} (hu : ∀ k, 0 < u k)
    (basis : ∀ i, ∃ k, v k = Pi.single i 1) : (gram v u).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply herm
    simp only [gram,IsSymm,transpose_sum,transpose_smul,transpose_vecMulVec]
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨k,hk⟩ := basis i
  rw [star_trivial,quadratic]
  refine sum_pos' (fun j _ => mul_nonneg (hu j).le (sq_nonneg _))
    ⟨k,mem_univ _,mul_pos (hu k) (sq_pos_of_ne_zero ?_)⟩
  simpa [hk] using hi

end Plum
end Plaquette
