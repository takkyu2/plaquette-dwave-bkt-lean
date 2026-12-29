module

public import Plaquette.BinProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Four-label thermal readout and exact reduction to two centered pair blocks at separated stamps. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

variable (l : Mol.Levels) (H : Sq κ) (β δ : ℝ)
def reading (m : ℕ) (u v : Fin N) (A B : Field κ) :=
  (∑ p : Profile m, ∑ q : Profile m, slope l δ p * slope l δ q *
    quartet (run H β δ) (circle N m) (pen l δ u p A) (pen l δ v q B)) / partition H β

theorem around_add (G : Sq κ) (γ s : ℝ) (m : ℕ) (A B : Field κ) :
    around G γ s (photo l H m δ A) (photo l H m δ B) =
    ∑ p : Profile m, ∑ q : Profile m, slope l δ p * slope l δ q *
      around G γ s (paper l H δ p A) (paper l H δ q B) := by
  simp only [photo,around,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

variable [Nonempty κ]

theorem early (m : ℕ) (u v : Fin N) (h : u < v) (A B : Field κ) :
    reading l H β δ m u v A B =
    around (Mol.Optic.unit m δ • H) (β/Mol.Optic.unit m δ) (stampTime u v)
      (photo l H m δ A) (photo l H m δ B) / partition H β := by
  rw [reading,around_add]
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  exact congrArg (slope l δ p * slope l δ q * ·) (trace_frame H β δ u v h
    (vec l δ p.2.2) (vec l δ q.2.2) false (A p.1 p.2.1) (B q.1 q.2.1))

theorem swap (m : ℕ) (u v : Fin N) (h : u < v) (A B : Field κ) :
    reading l H β δ m v u B A = reading l H β δ m u v A B := by
  rw [early l H β δ m u v h A B,reading,around_add]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [mul_comm (slope l δ q)]
  exact congrArg (slope l δ p * slope l δ q * ·) (trace_frame H β δ u v h
    (vec l δ p.2.2) (vec l δ q.2.2) true (A p.1 p.2.1) (B q.1 q.2.1))

end Bins
end Surface
end Plaquette
