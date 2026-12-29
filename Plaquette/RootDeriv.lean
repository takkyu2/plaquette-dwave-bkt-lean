module

public import Plaquette.RootSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two derivatives of the log trace from the actual diagonal Gibbs weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ℝ → CM (Fock ι)} {b x y B : ℝ}

def Tilt (Y : ℝ → CM (Fock ι)) (b : ℝ) :=
  (∀ x, (Y x).IsHermitian) ∧
    ∀ x y (i : Fock ι), diagonalWeight (Y y) i =
      Real.exp (b*(y-x)*i.card)*diagonalWeight (Y x) i

def numberSum (H : CM (Fock ι)) (j : ℕ) :=
  ∑ i : Fock ι, diagonalWeight H i * (i.card:ℝ)^j

theorem Tilt.term (h : Tilt Y b) (x : ℝ) (i : Fock ι) :
    HasDerivAt (fun y => diagonalWeight (Y y) i) (b*i.card*diagonalWeight (Y x) i) x := by
  have hh := ((((hasDerivAt_id' x).sub_const x).const_mul b).mul_const (i.card:ℝ)).exp
  have ht := hh.mul_const (diagonalWeight (Y x) i)
  rw [show (fun y => diagonalWeight (Y y) i) =
      (fun y => Real.exp (b*(y-x)*i.card)*diagonalWeight (Y x) i) by
        ext y; exact h.2 x y i]
  simpa using ht

theorem Tilt.moments (h : Tilt Y b) (x : ℝ) (j : ℕ) :
    HasDerivAt (fun y => numberSum (Y y) j) (b*numberSum (Y x) (j+1)) x := by
  unfold numberSum
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (h.term x i).mul_const ((i.card:ℝ)^j) using 1
  ring

theorem Tilt.mass (h : Tilt Y b) (x : ℝ) :
    HasDerivAt (fun y => massT (Y y)) (b*numberSum (Y x) 1) x := by
  have he (y : ℝ) : massT (Y y) = numberSum (Y y) 0 := by simp [massT_eq (h.1 y),numberSum]
  simp_rw [he]
  exact h.moments x 0

theorem mean_moment (H : CM (Fock ι)) : mean H = numberSum H 1 / massT H := by
  simp [mean,numberSum]

theorem Tilt.logarithm (h : Tilt Y b) (x : ℝ) :
    HasDerivAt (fun y => Real.log (massT (Y y))) (b*mean (Y x)) x := by
  rw [mean_moment,← mul_div_assoc]
  exact (h.mass x).log (massT_pos (h.1 x)).ne'

end Charge
end Plaquette
