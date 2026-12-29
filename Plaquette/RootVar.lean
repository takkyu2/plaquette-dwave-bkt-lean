module

public import Plaquette.RootDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Particle-number susceptibility in finite volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ℝ → CM (Fock ι)} {b x y B : ℝ}

theorem centered {H : CM (Fock ι)} (h : H.IsHermitian) (s : ℝ) :
    spread H s = numberSum H 2 - 2*s*numberSum H 1 + s^2*massT H := by
  rw [numberSum,numberSum,massT_eq h,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem variance_eq {H : CM (Fock ι)} (h : H.IsHermitian) :
    var H = (numberSum H 2 * massT H - numberSum H 1 ^ 2) / massT H ^ 2 := by
  have hp := massT_pos h
  rw [var,centered h,mean_moment]
  field_simp
  ring

theorem Tilt.respond (h : Tilt Y b) (x : ℝ) :
    HasDerivAt (fun y => mean (Y y)) (b*var (Y x)) x := by
  have hh := (h.moments x 1).div (h.mass x) (massT_pos (h.1 x)).ne'
  simp_rw [mean_moment,variance_eq (h.1 x)]
  convert hh using 1
  ring

end Charge
end Plaquette
