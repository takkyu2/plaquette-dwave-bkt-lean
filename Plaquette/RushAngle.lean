module

public import Plaquette.RushChord
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bounded weight for the two signs of unit charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

def sign (t : ℝ) (s : Bool) := if s then t else -t
def free (t : ℝ) (s : Bool) := phase (sign t s)
def factor (a t : ℝ) (s : Bool) := (a:ℂ)/(1-free t s)

def Charged (E : ι × Bool → CM κ) (W : CM κ) (t : ℝ) :=
  ∀ i, E i * W = free t i.2 • (W * E i)

theorem abs_sign (t : ℝ) (s : Bool) : |sign t s| = |t| := by cases s <;> simp [sign]

theorem free_cancel (t : ℝ) (s : Bool) : free (-t) s * free t s = 1 := by
  rw [free,free,← phase_add]
  cases s <;> simp [phase,sign]

theorem factor_eq (ht : |t| ≤ Real.pi) (hn : t ≠ 0) (a : ℝ) (s : Bool) :
    factor a t s * (1-free t s) = (a:ℂ) := by
  refine div_mul_cancel₀ _ (norm_pos_iff.mp ?_)
  have hv := away (t:=sign t s) (by rwa [abs_sign])
  rw [abs_sign] at hv
  unfold free
  linarith [abs_pos.mpr hn]

theorem factor_cap (ht : |t| ≤ Real.pi) (ha : |a| = |t|) (s : Bool) : ‖factor a t s‖ ≤ 2 := by
  by_cases hn : t = 0
  · simp [hn,factor,free,sign,phase]
  have hv := away (t:=sign t s) (by rwa [abs_sign])
  rw [abs_sign] at hv
  rw [factor,free,norm_div,Complex.norm_real,Real.norm_eq_abs,ha]
  exact (div_le_iff₀ (by linarith [abs_pos.mpr hn])).mpr hv

end Charge
end Plaquette
