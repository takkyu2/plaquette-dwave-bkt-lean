module

public import Plaquette.CubicOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Rayleigh criterion in the physical pair basis and its sparse coefficient vectors. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem large_mode {A : Sq J} (h : A.IsSymm) (x : J → ℝ)
    (hx : 0 < x ⬝ᵥ x) {c : ℝ} (hv : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ (e : ℝ) (v : J → ℝ), c ≤ e ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v := by
  have hh : Nonempty J := by
    by_contra! he
    simp [dotProduct] at hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (level h) univ_nonempty
  exact ⟨level h i,mode h i,le_of_mul_le_mul_right
    (hv.trans (diagonal_cap h (fun j => hi j (mem_univ _)) x)) hx,
    mode_norm h i,mode_eigen h i⟩

def pairDensity (μ : Sq κ →ₗ[ℝ] ℝ) (A : J → Sq κ) : Sq J :=
  Matrix.of fun i j => μ (A i * (A j)ᵀ)

omit [DecidableEq J] [Fintype J] in
theorem density_sym {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (A : J → Sq κ) :
    (pairDensity μ A).IsSymm := by
  ext i j
  simp only [pairDensity,transpose_apply,of_apply]
  rw [← h.tr,transpose_mul,transpose_transpose]

def combine (A : J → Sq κ) (v : J → ℝ) := ∑ i, v i • A i

omit [DecidableEq J] [DecidableEq κ] in
theorem combine_form (μ : Sq κ →ₗ[ℝ] ℝ) (A : J → Sq κ) (v : J → ℝ) :
    v ⬝ᵥ (pairDensity μ A *ᵥ v) = μ (combine A v * (combine A v)ᵀ) := by
  simp only [combine,transpose_sum,transpose_smul,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,map_sum,map_smul,smul_eq_mul,
    mulVec,dotProduct,pairDensity,of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {I : Type} [Fintype I]

def sparse (j : I → J) (w : I → ℝ) : J → ℝ :=
  ∑ i, Pi.single (j i) (w i)

omit [Fintype J] in
theorem sparse_get (j : I → J) (h : Function.Injective j) (w : I → ℝ) (i : I) :
    sparse j w (j i) = w i := by
  classical
  simp [sparse,Finset.sum_apply,Pi.single_apply,h.eq_iff]

theorem sparse_weight (j : I → J) (h : Function.Injective j) (w : I → ℝ) :
    sparse j w ⬝ᵥ sparse j w = ∑ i, w i ^ 2 := by
  conv_lhs => lhs; unfold sparse
  simp [sum_dotProduct,sparse_get j h,sq]

omit [Fintype κ] [DecidableEq κ] in
theorem sparse_combine (A : J → Sq κ) (j : I → J) (w : I → ℝ) :
    combine A (sparse j w) = ∑ i, w i • A (j i) := by
  simp only [combine,sparse,Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp [Pi.single_apply,ite_smul]

end Lattice
end Plaquette
