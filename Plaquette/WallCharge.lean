module

public import Plaquette.PathGrade
public import Plaquette.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Signed half-electron transfer across a seam of the full Hubbard wall. -/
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


namespace Phase


def electron (q : Bool) : ℝ := if q then -(1/2) else 1/2
def transfer (i : Lines W) := electron i.2.2
def seam (i : Lines W) := if i.1 then 0 else transfer i

section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def numberHalf (ι : Type) : Fock ι → ℝ := charge (fun _ => 1/2)

theorem hop_quiet (i j : ι) : Shift (numberHalf ι) (corrHop i j) 0 := by
  have ht (x y : ι) : Shift (numberHalf ι) (hop order x y) 0 := by
    simpa only [numberHalf,sub_self] using hop_shift order (fun _ => 1/2) x y
  exact (ht i j).add (ht j i)

theorem hub_quiet (i j : ι) : Shift (numberHalf ι) (hub i j) 0 := by
  have ht (x : ι) : Shift (numberHalf ι) (number x) 0 := number_shift _ _
  rw [hub,sub_eq_add_neg,← neg_smul]
  have he := (ht i).mul (ht j)
  rw [add_zero] at he
  exact ((ht i).add (ht j)).add (he.smul _)

theorem mode_transfer (x : ι) (b : Bool) : Shift (numberHalf ι) (modeOp b x) (electron b) := by
  have h := create_shift order (fun _ => 1/2) x
  cases b
  · exact h
  · exact h.transpose
end

theorem wall_tracker (a : Layers d W P E) (s : Signs W) (g z : ℝ) (w : α → ℝ) :
    Tracker (wall a s g z w) (numberHalf (Row d W)) transfer := by
  have he : Shift (numberHalf (Row d W)) (a.piece s g) 0 := by
    rw [Layers.piece_eq,Layers.stack]
    apply Shift.add
    · apply Shift.sum
      intro j _
      unfold Layers.layer
      exact (Shift.sum (fun _ _ => hub_quiet _ _)).add
        (Shift.sum (fun _ _ => (hop_quiet _ _).smul _))
    · exact Shift.sum (fun _ _ => Shift.sum (fun _ _ => (hop_quiet _ _).smul _))
  refine ⟨?_,fun _ _ => (mode_transfer _ _).smul _⟩
  intro u
  simp only [wall,sub_eq_add_neg,← neg_smul]
  exact (he.add ((shift_id _).smul _)).smul _

end Phase

end Surface
end Plaquette
