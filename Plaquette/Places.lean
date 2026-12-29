module

public import Plaquette.Spanning
public import Plaquette.GroundSpace
public import Plaquette.LinkBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local matrix copies. The graded commutation law at distinct
squares is derived from the CAR of just the single-electron matrices. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Rep (κ : Type) [Fintype κ] [DecidableEq κ] where
  atSite : Op Orb →ₐ[ℝ] Sq κ
  tr : ∀ A, atSite Aᵀ = (atSite A)ᵀ

namespace Rep

variable (E : Rep κ)

theorem proj {P : Op Orb} (h : Projection P) : Projection (E.atSite P) where
  symm := by rw [IsSymm,← E.tr,h.symm.eq]
  idem := by rw [← map_mul,h.idem]

theorem sym {A : Op Orb} (h : A.IsSymm) : (E.atSite A).IsSymm := by
  rw [IsSymm,← E.tr,h.eq]

theorem comm {V : Sq κ}
    (he : ∀ i t, Commute V (E.atSite (act1 t i))) (A : Op Orb) : Commute V (E.atSite A) :=
  fock_commute Fin.val E.atSite V (fun i => he i false) (fun i => he i true) A

theorem turn {V : Sq κ}
    (he : ∀ i t, V * E.atSite (act1 t i) = -(E.atSite (act1 t i) * V)) (A : Op Orb) :
    V * E.atSite A = E.atSite (parity * A * parity) * V := by
  have hl := E.comm (V := E.atSite parity * V) (A := A) (by
    intro i t
    have ht : parity * act1 t i = -(act1 t i * parity) := by
      cases t
      · exact parity_C _
      · exact parity_D _
    rw [Commute,SemiconjBy,Matrix.mul_assoc,he,mul_neg,← Matrix.mul_assoc,← map_mul,
      ht,map_neg,map_mul,neg_mul,neg_neg,Matrix.mul_assoc])
  have ht := congrArg (E.atSite parity * ·) hl.eq
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,parity_sq,map_one,one_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,← map_mul] at ht
  exact ht

theorem pass {V : Sq κ}
    (he : ∀ i t, V * E.atSite (act1 t i) = -(E.atSite (act1 t i) * V))
    {A : Op Orb} (h : Commute parity A) : Commute V (E.atSite A) := by
  rw [Commute,SemiconjBy,E.turn he,h.eq,Matrix.mul_assoc,parity_sq,mul_one]

end Rep

def Apart (L R : Rep κ) : Prop :=
  ∀ i j t u, L.atSite (act1 t i) * R.atSite (act1 u j) =
    -(R.atSite (act1 u j) * L.atSite (act1 t i))

namespace Apart

variable {L R : Rep κ} (h : Apart L R)
include h

theorem symm : Apart R L := by
  intro i j t u
  rw [h j i u t,neg_neg]

theorem right {B : Op Orb} (hb : Commute parity B) (A : Op Orb) :
    Commute (L.atSite A) (R.atSite B) := by
  apply Commute.symm
  apply L.comm
  intro i t
  exact (R.pass (fun j u => h i j t u) hb).symm

theorem left {A : Op Orb} (ha : Commute parity A) (B : Op Orb) :
    Commute (L.atSite A) (R.atSite B) := (h.symm.right ha B).symm

end Apart

omit [DecidableEq κ] in
theorem turn_mul {A B X : Sq κ} (ha : X*A = -(A*X)) (hb : X*B = -(B*X)) :
    Commute X (A*B) := by
  rw [Commute,SemiconjBy,← Matrix.mul_assoc,ha,neg_mul,Matrix.mul_assoc A X,hb,mul_neg,
    neg_neg,Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem commute_tr {A B : Sq κ} (h : Commute A B) : Commute Aᵀ Bᵀ := by
  have he := congrArg Matrix.transpose h.eq.symm
  rwa [transpose_mul,transpose_mul] at he


end Lattice
end Plaquette
