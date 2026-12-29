module

public import Plaquette.OrbitCar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The time labels in the list may repeat. Each occurrence has its own Fock space. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]


abbrev Paths (C : Type) : List α → Type
  | [] => Unit
  | _ :: l => Fock C × Paths C l

instance pathFinite : (l : List α) → Fintype (Paths C l)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: l => @instFintypeProd (Fock C) (Paths C l) inferInstance (pathFinite l)

instance pathDecide : (l : List α) → DecidableEq (Paths C l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: l => @instDecidableEqProd (Fock C) (Paths C l) inferInstance (pathDecide l)

def stamp : (l : List α) → Paths C l → ℝ
  | [] => fun _ => 1
  | _ :: l => fun (z : Fock C × Paths C l) => (-1:ℝ)^z.1.card * stamp l z.2

def parityList (C : Type) [DecidableEq C] (l : List α) : Sq (Paths C l) := diagonal (stamp l)

omit [Fintype C] [DecidableEq C] in
theorem stamp_sq (l : List α) (x : Paths C l) : stamp l x * stamp l x = 1 := by
  induction l with
  | nil => simp [stamp]
  | cons _ l ih =>
    obtain ⟨s,y⟩ := x
    rw [stamp,mul_mul_mul_comm,ih,← mul_pow]
    simp

omit [Fintype C] in
theorem parityList_T (l : List α) : (parityList C l)ᵀ = parityList C l := diagonal_transpose _

theorem parityList_sq (l : List α) : parityList C l * parityList C l = 1 := by
  rw [parityList,diagonal_mul_diagonal]
  simp only [stamp_sq,diagonal_one]

omit [Fintype C] in
theorem parityList_cons (u : α) (l : List α) :
    parityList C (u::l) = parity C ⊗ₖ parityList C l := by
  change @Eq (Sq (Fock C × Paths C l)) _ _
  change diagonal (fun z : Fock C × Paths C l => (-1:ℝ)^z.1.card * stamp l z.2) = _
  ext ⟨s,p⟩ ⟨t,q⟩
  by_cases hs : s = t <;> by_cases hp : p = q <;>
    simp [parityList,parity,hs,hp]

def remove (f : α → C → ℝ) : (l : List α) → Sq (Paths C l)
  | [] => 0
  | u :: l => takeSlot (f u) ⊗ₖ parityList C l + (1:Op C) ⊗ₖ remove f l

def metric (l : List α) (f h : α → C → ℝ) := (l.map (fun u => f u ⬝ᵥ h u)).sum

omit [Fintype C] [DecidableEq C] in
theorem neg_kronecker (x : Sq C) (y : Sq α) : (-x) ⊗ₖ y = -(x ⊗ₖ y) := by
  ext; simp

omit [Fintype C] [DecidableEq C] in
theorem kronecker_neg (x : Sq C) (y : Sq α) : x ⊗ₖ (-y) = -(x ⊗ₖ y) := by
  ext; simp

theorem remove_parity (f : α → C → ℝ) (l : List α) :
    parityList C l * remove f l = -(remove f l * parityList C l) := by
  induction l with
  | nil => simp [remove]
  | cons u l ih =>
    rw [remove,parityList_cons,mul_add,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,slot_parity,ih]
    rw [neg_kronecker,kronecker_neg]; abel

end Surface
end Plaquette
