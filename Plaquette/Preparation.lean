module

public import Plaquette.Peierls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Preparing a one-square pure state by a complete family of Kraus
matrices. Other even local observables are preserved. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

set_option maxRecDepth 4000

def prepare (μ : Sq κ →ₗ[ℝ] ℝ) (F : Rep κ) (v : Vec) : Sq κ →ₗ[ℝ] ℝ :=
  let t := fun i => F.atSite (vecMulVec v (Pi.single i 1))
  { toFun A := ∑ i, μ ((t i)ᵀ * A * t i)
    map_add' X Y := by simp only [mul_add,add_mul,map_add,sum_add_distrib]
    map_smul' r A := by simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,
      RingHom.id_apply,smul_sum] }

def reset (F : Rep κ) (v : Vec) (i : Fock Orb) := F.atSite (vecMulVec v (Pi.single i 1))

theorem reset_pair (F : Rep κ) (v : Vec) (i : Fock Orb) (A : Op Orb) :
    (reset F v i)ᵀ * F.atSite A * reset F v i =
      (v ⬝ᵥ (A *ᵥ v)) • F.atSite (Matrix.single i i 1) := by
  have hv : vecMulVec (Pi.single i (1:ℝ)) (Pi.single i (1:ℝ)) = Matrix.single i i 1 := by
    ext j k
    by_cases he : i = j <;> by_cases hf : i = k <;>
      simp [vecMulVec_apply,Pi.single_apply,Matrix.single_apply,he,hf,eq_comm]
  rw [reset,← F.tr,Matrix.mul_assoc,← map_mul,← map_mul,transpose_vecMulVec,mul_vecMulVec,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,hv,map_smul]

theorem reset_all (F : Rep κ) {v : Vec} (hv : v ⬝ᵥ v = 1) :
    ∑ i, (reset F v i)ᵀ * reset F v i = 1 := by
  have he := reset_pair F v
  have hh (i : Fock Orb) : (reset F v i)ᵀ * reset F v i = F.atSite (Matrix.single i i 1) := by
    have hx := he i 1
    rwa [map_one,mul_one,one_mulVec,hv,one_smul] at hx
  simp only [hh,← map_sum,Matrix.sum_single_one,map_one]

theorem prepare_eq (μ : Sq κ →ₗ[ℝ] ℝ) (F : Rep κ) (v : Vec) (A : Sq κ) :
    prepare μ F v A = ∑ i, μ ((reset F v i)ᵀ * A * reset F v i) := rfl

theorem Law.prepare_pure {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) (F : Rep κ) {v : Vec}
    (hv : v ⬝ᵥ v = 1) : Law (prepare μ F v) where
  one := by simp only [prepare_eq,mul_one,← map_sum,reset_all F hv,hm.one]
  tr := by
    intro X
    rw [prepare_eq,prepare_eq]
    apply sum_congr rfl
    intro i _
    rw [← hm.tr,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,Matrix.mul_assoc]
  pos := by
    intro A ha
    rw [prepare_eq]
    refine sum_nonneg fun i _ => hm.pos fun y => ?_
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    exact ha _

theorem Law.prepare_at {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) (F : Rep κ) (v : Vec) (A : Op Orb) :
    prepare μ F v (F.atSite A) = v ⬝ᵥ (A *ᵥ v) := by
  simp only [prepare_eq,reset_pair,← map_sum,← Finset.smul_sum,Matrix.sum_single_one,map_one]
  rw [map_smul,smul_eq_mul,hm.one,mul_one]

theorem prepare_off (μ : Sq κ →ₗ[ℝ] ℝ) {F G : Rep κ} (h : Apart F G) {v : Vec}
    (hv : v ⬝ᵥ v = 1) {A : Op Orb} (ha : Commute parity A) :
    prepare μ F v (G.atSite A) = μ (G.atSite A) := by
  have ht (i : Fock Orb) : (reset F v i)ᵀ * G.atSite A * reset F v i =
      (reset F v i)ᵀ * reset F v i * G.atSite A := by
    rw [Matrix.mul_assoc,(show Commute (reset F v i) (G.atSite A) from h.right ha _).symm.eq,
      Matrix.mul_assoc]
  simp only [prepare_eq,ht,← map_sum,← Matrix.sum_mul,reset_all F hv,one_mul]

end Lattice
end Plaquette
