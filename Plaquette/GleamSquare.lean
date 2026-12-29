module

public import Plaquette.GleamLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The Peierls phase and the conserved charge for a square crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

open Crystal
open Crystal.Flow (length length_pos)
variable {n d : ℕ} {i j : Fin n} {b : Cycle d}

variable {W P E : Type} [Fintype W] [DecidableEq W] [Fintype P] [Fintype E]

def through (W : Type) [Fintype W] [DecidableEq W] (g : ℝ) (i : Fin n) (x : Grid n d) :=
  (g*direction i x) • ∑ j : W, hop order (Crystal.step i x,j) (x,j)

theorem two (g : ℝ) (j : Fin n) (x : Grid n d) :
    through W g j x + (through W g j x)ᵀ = Crystal.near W g j x := by
  simp only [through,transpose_smul,transpose_sum,← smul_add,← sum_add_distrib,Finset.smul_sum,Crystal.near]
  apply sum_congr rfl
  intro k _
  simp only [corrHop,hop,transpose_mul,transpose_transpose]

theorem thread_drive (g : ℝ) (i : Fin n) (b : Cycle d) (t : ℝ) (j : Fin n) (x : Grid n d) :
    pair (through W g j x) (thread i b j x) t = drive W g i b t j x := by
  simp only [through,pair,transpose_smul,transpose_sum,Mirror.liftR_smul,liftR_sum,Finset.smul_sum,
    ← sum_add_distrib,drive,bond]
  apply sum_congr rfl
  intro k _
  simp only [hop,transpose_mul,transpose_transpose,smul_comm (phase _ _)]

variable (u : UnitCell W P E)
theorem threaded (g : ℝ) (i : Fin n) (b : Cycle d) (t : ℝ) :
    Crystal.H u g i b t = -driven (∑ x, home u x) (through W g) i b t := by
  simp only [Crystal.H,driven,thread_drive]

theorem current_sum (g : ℝ) (n d : ℕ) :
    untwisted (∑ x : Grid n d, home u x) (through W g) = -plain u g n d := by
  simp only [untwisted,two,plain,neg_neg]

def value (W : Type) (i : Fin n) (b : Cycle d) (y : Modes n d W) := ramp i b y.1

theorem neutral (i : Fin n) (b : Cycle d) :
    Shift (charge (value W i b)) (∑ x, home u x) 0 := by
  refine Shift.sum fun x _ => Shift.add (Shift.sum fun p _ => ?_)
    (Shift.sum fun k _ => Shift.smul ?_ _)
  · let f := value W i b
    have ht (y : Modes n d W) := number_shift f y
    rw [hub,sub_eq_add_neg,← neg_smul]
    have he := (ht (x,(u.onsite p).1)).mul (ht (x,(u.onsite p).2))
    rw [add_zero] at he
    exact ((ht _).add (ht _)).add (he.smul _)
  have ht (y z : W) : Shift (charge (value W i b)) (hop order (x,y) (x,z)) 0 := by
    simpa only [value,sub_self] using hop_shift order (value W i b) (x,y) (x,z)
  exact (ht _ _).add (ht _ _)

theorem transfer (i : Fin n) (b : Cycle d) (j : Fin n) (x : Grid n d) (g : ℝ) :
    Shift (charge (value W i b)) (through W g j x) (ramp i b (Crystal.step j x)-ramp i b x) :=
  (Shift.sum fun k _ => hop_shift order (value W i b) (Crystal.step j x,k) (x,k)).smul _

end Gleam
end Plaquette
