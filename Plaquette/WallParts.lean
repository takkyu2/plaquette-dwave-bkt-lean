module

public import Plaquette.SeamCost
public import Plaquette.Laminate
public import Plaquette.PortSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Physical odd channels and the two even half Hamiltonians of a cut. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mode_grade (i : ι) (b : Bool) : Grade (parity ι) (modeOp b i) (-1) := by
  rw [Grade,neg_one_smul]
  cases b
  · exact parity_create i
  · exact parity_down i

theorem corr_grade (i j : ι) : Grade (parity ι) (corrHop i j) 1 := by
  have he (x y : ι) : Grade (parity ι) (hop order x y) 1 := by
    have h := (mode_grade x false).mul (mode_grade y true)
    rw [neg_mul_neg,one_mul] at h
    exact h
  exact (he i j).add (he j i)

theorem hub_grade (i j : ι) : Grade (parity ι) (hub i j) 1 := by
  have he (x : ι) : Grade (parity ι) (number x) 1 := by
    rw [← occupancy order]
    have h := (mode_grade x false).mul (mode_grade x true)
    rw [neg_mul_neg,one_mul] at h
    exact h
  rw [hub,sub_eq_add_neg,← neg_smul]
  have h := (he i).mul (he j)
  rw [one_mul] at h
  exact ((he i).add (he j)).add (h.scale _)

variable (a : Layers d W P E) (s : Signs W) (g z : ℝ)

theorem piece_grade :
    Grade (parity (Row d W)) (a.piece s g) 1 := by
  rw [Layers.piece_eq,Layers.stack]
  apply Grade.add
  · apply Grade.sum
    intro j _
    unfold Layers.layer
    exact (Grade.sum (fun _ _ => hub_grade _ _)).add
      (Grade.sum (fun _ _ => (corr_grade _ _).scale _))
  · exact Grade.sum (fun _ _ => Grade.sum (fun _ _ => (corr_grade _ _).scale _))

abbrev Lines (W : Type) := Bool × W × Bool

def bank (d : ℕ) (b : Bool) : Fin (d+1) := if b then Fin.last d else 0

def post (d : ℕ) (i : Lines W) : Op (Row d W) :=
  modeOp i.2.2 (bank d i.1,i.2.1)

def wall (w : α → ℝ) : Slice (Lines W) (Fock (Row d W)) α where
  stay u := w u • (a.piece s g - (z/2) • 1)
  pass u i := Real.sqrt (w u * g) • post d i

theorem wall_graded (w : α → ℝ) :
    Graded (wall a s g z w) (parity (Row d W)) := by
  refine ⟨parity_sq,?_,?_⟩
  · intro u
    have he : Grade (parity (Row d W)) 1 1 := by simp [Grade]
    change Grade _ (w u • (a.piece s g - (z/2) • 1)) _
    rw [sub_eq_add_neg,← neg_smul]
    exact ((piece_grade a s g).add (he.scale _)).scale _
  · intro u i
    exact (mode_grade _ _).scale _


end Surface
end Plaquette
