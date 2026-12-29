module

public import Plaquette.PrismSelection
public import Plaquette.PrismPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Recovery of all transition amplitudes from just six readings per weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def read (x y : Vec) (W : Op Orb) (m : Mark) : ℝ :=
  formW W (ket x y m) (ket x y (mate m))

def diag (D : Reading) (a c j : Bool) : ℝ :=
  if a then D (!j,if c then 1 else 0) else D (j,if c then 0 else 1)

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    {W : Op Orb} (w : FunctionOf (energy (h U d μ t α) E) W)
include u w
variable (a c j b q k z : Bool)

theorem equal_entry :
    entry x y W a c j b a c j b = diag (read x y W) a c j := by
  have m (s t : Bool) : entry x y W false s t b false s t b =
      read x y W (t,if s then 0 else 1) := by
    have p : entry x y W false s t b false s t b =
        entry x y W false s t false false s t false := by
      cases b
      · rfl
      · simpa [ε] using both_spin u w false s t false false s t false
    rw [p]
    cases s
    · simp [read,mate,ket,ray,entry,leg,low,ladder,lower_eq]
    · rfl
  cases a
  · exact m c j
  · rw [hole_eq u w,m]
    cases c <;> rfl

theorem same_entry :
    entry x y W a c j b a q k z =
      if c = q ∧ j = k ∧ b = z then diag (read x y W) a c j else 0 := by
  split
  · rename_i e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact equal_entry u w a c j b
  · rename_i e
    by_cases l : c = q
    · subst q
      by_cases h : j = k
      · subst k
        apply spin_zero u w
        cases c <;> cases b <;> cases z <;> simp [upAt,ε] at *
      · apply reflection_zero u w
        cases j <;> cases k <;> cases a <;> norm_num [ε] at *
    · apply charge_zero u w
      cases c <;> cases q <;> simp [numberAt,ε] at * <;> linarith

theorem other_eq :
    entry x y W true false (!j) (!b) false true j b = ε b * read x y W (j,2) := by
  have g : entry x y W true false (!j) true false true j false = read x y W (j,2) := by
    simp [read,ket,mate,ray,entry,leg,ladder,lower_eq,low,F]
  cases b
  · simpa [ε] using g
  · simpa [g,ε] using both_spin u w true false (!j) true false true j false

theorem other_entry :
    entry x y W true q k z false c j b =
      if c = true ∧ q = false ∧ k = !j ∧ z = !b then ε b * read x y W (j,2) else 0 := by
  split
  · rename_i e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact other_eq u w j b
  · rename_i e
    by_cases l : c = true ∧ q = false
    · obtain ⟨rfl,rfl⟩ := l
      by_cases v : k = !j
      · subst k
        apply spin_zero u w
        cases z <;> cases b <;> norm_num [upAt,half,ε] at *
      · apply reflection_zero u w
        cases j <;> cases k <;> norm_num [ε] at *
    · apply charge_zero u w
      cases c <;> cases q <;> norm_num [numberAt,mass,ε] at *

theorem forward_entry :
    entry x y W false c j b true q k z =
      if c = true ∧ q = false ∧ k = !j ∧ z = !b then ε b * read x y W (j,2) else 0 := by
  rw [entry_swap w]
  exact other_entry u w c j b q k z

end Prism

end Seven
end Plaquette
