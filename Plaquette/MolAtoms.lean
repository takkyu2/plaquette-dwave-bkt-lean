module

public import Plaquette.MolInstall
public import Plaquette.MolBeam
public import Plaquette.Molecule
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Coordinates of a physical molecule in either orientation. The reflection acts on the two diagonals together. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix
open Molecule (Atom)

def face (s : Bool) : Fin 7 ≃ Atom where
  toFun := if s then ![.inl 1,.inl 3,.inl 0,.inl 2,.inr 1,.inr 0,.inr 2]
    else ![.inl 0,.inl 2,.inl 1,.inl 3,.inr 0,.inr 1,.inr 2]
  invFun := Sum.elim (if s then ![2,0,3,1] else ![0,2,1,3])
    (if s then ![5,4,6] else ![4,5,6])
  left_inv i := by cases s <;> fin_cases i <;> rfl
  right_inv i := by cases s <;> rcases i with i|i <;> fin_cases i <;> rfl

def slotMap : (Fin 7 × Bool) ≃ Orb :=
  Equiv.ofBijective (Function.uncurry Seven.slot)
    (by rw [Fintype.bijective_iff_injective_and_card];exact ⟨Seven.slot_injective,by simp⟩)

def spinMap (s : Bool) : Orb ≃ (Atom × Bool) :=
  slotMap.symm.trans ((face s).prodCongr (Equiv.refl Bool))

theorem spinMap_slot (s : Bool) (j : Fin 7) (t : Bool) :
    spinMap s (Seven.slot j t) = (face s j,t) := by
  change spinMap s (slotMap (j,t)) = _
  rw [spinMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mapped_pin (s j b v : Bool) :
    spinMap s (pinEnd (Seven.Prism.orbitalAt s j) b v) = (Molecule.endpt j v,b) := by
  rw [pinEnd,spinMap_slot]
  cases s <;> cases j <;> cases v <;> rfl

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem corners_D (s : Bool) (f : Atom → Bool → ι) :
    D order (fun j => f (face s (Seven.corner j))) =
      D order (fun j => f (.inl j)) := by
  cases s
  · have h (j : Fin 4) : face false (Seven.corner j) = Sum.inl j := by fin_cases j <;> rfl
    simp only [h]
  have h (j : Fin 4) : face true (Seven.corner j) = Sum.inl ((![1,0,3,2] : Fin 4 → Fin 4) j) := by
    fin_cases j <;> rfl
  simp only [h]
  norm_num [D,Fin.sum_univ_succ,singlet]
  module

theorem oriented_D (s : Bool) (e : Orb ↪ ι) (f : Atom → Bool → ι)
    (h : ∀ j b, e (Seven.slot j b) = f (face s j) b) :
    (install e s).atSite Seven.pairD = D order (fun j => f (.inl j)) := by
  rw [← corners_D s f]
  simp only [Seven.pairD,D,singlet,map_smul,map_sum,map_add,map_mul,installed,
    Seven.cornerSlot,h]

end

end Mol
end Plaquette
