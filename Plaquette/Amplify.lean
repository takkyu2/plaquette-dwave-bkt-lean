module

public import Plaquette.GroundSpace
public import Plaquette.ComplexBounds
import Mathlib.Tactic.Positivity

/-! Changing basis and adding spectator degrees of freedom preserve all
hypotheses needed in the local lowering test. This also covers realification
of a complex symmetric-part estimate. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Plaquette
open Tensor

structure Amplify (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  op : Sq ι →ₐ[ℝ] Sq κ
  adj : ∀ A, op Aᵀ = (op A)ᵀ
  positive : ∀ {A}, (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) → ∀ y, 0 ≤ y ⬝ᵥ (op A *ᵥ y)
  bound : ∀ {A c}, Bound A c → Bound (op A) c

namespace Amplify
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

def trans (f : Amplify ι κ) (g : Amplify κ τ) : Amplify ι τ where
  op := g.op.comp f.op
  adj := by intro A; rw [AlgHom.comp_apply,AlgHom.comp_apply,f.adj,g.adj]
  positive := fun h => g.positive (f.positive h)
  bound := fun h => g.bound (f.bound h)

def keep (ι : Type) [Fintype ι] [DecidableEq ι] : Amplify ι ι where
  op := AlgHom.id _ _
  adj := fun _ => rfl
  positive := id
  bound := id

theorem proj (f : Amplify ι κ) {A : Sq ι} (h : Projection A) : Projection (f.op A) where
  symm := by rw [IsSymm,← f.adj,h.symm.eq]
  idem := by rw [← map_mul,h.idem]

theorem compare (f : Amplify ι κ) {A B : Sq ι} {δ : ℝ}
    (h : ∀ x, δ * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x)) (y : κ → ℝ) :
    δ * (y ⬝ᵥ (f.op A *ᵥ y)) ≤ y ⬝ᵥ (f.op B *ᵥ y) := by
  have e : ∀ x, 0 ≤ x ⬝ᵥ ((B - δ • A) *ᵥ x) := by
    intro x
    simpa only [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      sub_nonneg] using h x
  simpa only [map_sub,map_smul,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] using f.positive e y

def grand (ι : Type) [Fintype ι] [DecidableEq ι] : Amplify (Fock ι) (Sector ι none) where
  op := Matrix.reindexAlgEquiv ℝ ℝ
    (Equiv.subtypeUnivEquiv fun _ => Or.inl rfl).symm |>.toAlgHom
  adj := fun _ => rfl
  positive := by
    intro A h x
    let e : Sector ι none ≃ Fock ι := Equiv.subtypeUnivEquiv fun _ => Or.inl rfl
    change 0 ≤ x ⬝ᵥ (A.submatrix e e *ᵥ x)
    have h₁ := h (x ∘ e.symm)
    simp only [mulVec,dotProduct] at h₁ ⊢
    rw [← Equiv.sum_comp e] at h₁
    apply le_trans h₁
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    simp
  bound := fun h => h.restrict Subtype.val_injective

theorem grand_op (A : Op ι) : (grand ι).op A = block none A := rfl

def twice (ι : Type) [Fintype ι] [DecidableEq ι] : Amplify ι (ι × Bool) where
  op := pad Bool
  adj := pad_transpose Bool
  positive := fun h x => by rw [pad_quad]; exact sum_nonneg fun _ _ => h _
  bound := by
    intro A c h
    change Bound (A ⊗ₖ (1 : Sq Bool)) c
    constructor
    · rintro ⟨i,b⟩
      cases b <;> simpa [Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply] using h.1 i
    · rintro ⟨i,b⟩
      cases b <;> simpa [Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply] using h.2 i

theorem twice_op (A : Sq ι) : (twice ι).op A = dbl (liftR A) := by
  change (A ⊗ₖ (1 : Sq Bool)) = _
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [dbl]

end Amplify
end Plaquette
