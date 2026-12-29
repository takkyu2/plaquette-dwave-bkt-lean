module

public import Plaquette.Join
import Mathlib.Tactic.Ring

/-! Local embeddings with the complement determined by the injection of
one-electron modes. The complement is arbitrary and may be empty. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker

namespace Plaquette
open Tensor

section
variable {ι : Type} (κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pad : Sq ι →ₐ[ℝ] Sq (ι × κ) := AlgHom.ofLinearMap
  { toFun := fun A => A ⊗ₖ (1 : Sq κ)
    map_add' := fun _ _ => add_kronecker _ _ _
    map_smul' := fun _ _ => smul_kronecker _ _ _ }
  one_kronecker_one
  (fun A B => by
    change (A * B) ⊗ₖ (1 : Sq κ) = (A ⊗ₖ 1) * (B ⊗ₖ 1)
    rw [← mul_kronecker_mul,mul_one])

theorem pad_quad (A : Sq ι) (x : ι × κ → ℝ) :
    x ⬝ᵥ (pad κ A *ᵥ x) = ∑ k, (fun i => x (i,k)) ⬝ᵥ (A *ᵥ fun i => x (i,k)) := by
  change x ⬝ᵥ ((A ⊗ₖ (1 : Sq κ)) *ᵥ x) = _
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply]
  rw [sum_comm]
  simp

theorem pad_transpose (A : Sq ι) : pad κ Aᵀ = (pad κ A)ᵀ := by
  change Aᵀ ⊗ₖ (1 : Sq κ) = (A ⊗ₖ (1 : Sq κ))ᵀ
  rw [← kroneckerMap_transpose,transpose_one]

end

namespace Wedge
variable {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (v : Fin a ↪ ι)

abbrev Outside (v : Fin a ↪ ι) := {j : ι // j ∉ Set.range v}

def splitModes : Fin a ⊕ Outside v ≃ ι :=
  (Equiv.sumCongr (Equiv.ofInjective v v.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range v))

def embed : Op (Fin a) →ₐ[ℝ] Op ι :=
  (join (splitModes v)).push.comp (pad (Fock (Outside v)))

theorem trans (A : Op (Fin a)) : embed v Aᵀ = (embed v A)ᵀ := by
  rw [embed,AlgHom.comp_apply,AlgHom.comp_apply,pad_transpose,Signed.push_transpose]

theorem projection {A : Op (Fin a)} (h : Projection A) : Projection (embed v A) where
  symm := by rw [IsSymm,← trans,h.symm.eq]
  idem := by rw [← map_mul,h.idem]

theorem symm {A : Op (Fin a)} (h : A.IsSymm) : (embed v A).IsSymm := by
  rw [IsSymm,← trans,h.eq]

theorem compare {A B : Op (Fin a)} {δ : ℝ}
    (h : ∀ x, δ * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x)) (x : Fock ι → ℝ) :
    δ * (x ⬝ᵥ (embed v A *ᵥ x)) ≤ x ⬝ᵥ (embed v B *ᵥ x) := by
  rw [embed,AlgHom.comp_apply,AlgHom.comp_apply,Signed.quad,Signed.quad,pad_quad,pad_quad,
    Finset.mul_sum]
  exact sum_le_sum fun _ _ => h _

theorem create_eq (i : Fin a) : embed v (create Fin.val i) = create order (v i) :=
  left_up (splitModes v) i

theorem outside (i : Outside v) :
    create order i.val = (join (splitModes v)).push (string a ⊗ₖ create order i) :=
  (right_up (splitModes v) i).symm

theorem hop_eq (i j : Fin a) : embed v (hop Fin.val i j) = hop order (v i) (v j) := by
  rw [hop,hop,map_mul,trans,create_eq,create_eq]

theorem number_eq (i : Fin a) : embed v (number i) = number (v i) := by
  rw [← occupancy Fin.val,← occupancy order,map_mul,trans,create_eq]

theorem off_hop {i j : ι} (hi : i ∉ Set.range v) (hj : j ∉ Set.range v) :
    hop order i j = (join (splitModes v)).push
      ((1 : Op (Fin a)) ⊗ₖ hop order (⟨i,hi⟩ : Outside v) ⟨j,hj⟩) := by
  have he : (string a)ᵀ = string a := diagonal_transpose _
  rw [hop,outside v ⟨i,hi⟩,outside v ⟨j,hj⟩,← Signed.push_transpose,← map_mul,
    ← kroneckerMap_transpose,he,← mul_kronecker_mul,string_sq]
  rfl

theorem off_commute {i j : ι} (hi : i ∉ Set.range v) (hj : j ∉ Set.range v)
    (A : Op (Fin a)) : Commute (hop order i j) (embed v A) := by
  rw [Commute,SemiconjBy,off_hop v hi hj,embed,AlgHom.comp_apply]
  change _ * (join (splitModes v)).push (A ⊗ₖ 1) =
    (join (splitModes v)).push (A ⊗ₖ 1) * _
  rw [← map_mul,← map_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    one_mul,mul_one,one_mul,mul_one]

theorem off_number {i : ι} (hi : i ∉ Set.range v) (A : Op (Fin a)) :
    Commute (number i) (embed v A) := by
  rw [← occupancy order]
  exact off_commute v hi hi A

end Wedge
end Plaquette
