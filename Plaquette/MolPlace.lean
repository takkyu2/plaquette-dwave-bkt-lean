module

public import Plaquette.PrismHop
public import Plaquette.Places
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Seven-site copies of the full Fock algebra with a geometric orientation for each molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

abbrev Orb := Seven.Orb
abbrev Vec := Seven.Vec
abbrev Labels := Bool × Bool
abbrev Two := Op Orb
abbrev parity := Seven.Prism.string
abbrev C (i : Orb) := create Fin.val i
def act1 (take : Bool) (i : Orb) : Op Orb := if take then (C i)ᵀ else C i

theorem parity_sym : parity.IsSymm := diagonal_transpose _
theorem parity_sq : parity * parity = 1 := by
  rw [parity,Seven.Prism.string,diagonal_mul_diagonal]
  have e : (fun s : Fock Orb => (-1:ℝ)^s.card * (-1:ℝ)^s.card) = fun _ => 1 := by
    funext s
    rw [← mul_pow]
    norm_num
  rw [e];rfl

theorem parity_C (i : Orb) : parity * C i = -(C i * parity) := Seven.Prism.parity_C i
theorem parity_D (i : Orb) : parity * (C i)ᵀ = -((C i)ᵀ * parity) := by
  have e := congrArg Matrix.transpose (parity_C i)
  rw [transpose_mul,transpose_neg,transpose_mul,parity_sym.eq] at e
  rw [e,neg_neg]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Rep (κ : Type) [Fintype κ] [DecidableEq κ] where
  side : Bool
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
theorem parity_act (i : Orb) (t : Bool) :
    parity * act1 t i = -(act1 t i * parity) := by
  cases t
  · exact parity_C _
  · exact parity_D _

def orient (a b : Bool) := xor a b
def between (L R : Rep κ) := orient L.side R.side
theorem swapped (L R : Rep κ) : between R L = between L R := by
  unfold between orient
  cases L.side <;> cases R.side <;> rfl

end Mol
end Plaquette
