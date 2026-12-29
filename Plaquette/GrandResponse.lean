module

public import Plaquette.GrandUniform
public import Plaquette.Susceptibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A positive lower limit of the unscaled two-dimensional equilibrium curvature on each axis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Window
include h
theorem weak : P.g ≤ 1 :=
  (le_min_iff.mp h.cutoff).2.trans (min_le_left ..)

theorem lamp : |P.lam| ≤ 11/10 := by
  rw [abs_of_nonneg (by linarith [h.lambda])]
  exact h.lambda'

theorem rate : Big (width P c) :=
  (width_range h.large h.ok.setting h.lambda h.lambda').1

theorem upper (n : ℕ) (i : Bool) :
    |stiffness (hub P r m q) n none P.β i| ≤ P.g^2 * curvature (fixedCost r m q 2) :=
  (Square.response h.ok.matchL r m q h.lamp h.ok.setting.inside h.ok.positive h.weak
    h.e h.ok.lower h.ok.upper n i).1

theorem beta_stiffness :
    ∀ᶠ n in atTop, ∀ i,
      floorS P c r m q / 2 * P.g^2 < stiffness (hub P r m q) n none P.β i := by
  filter_upwards [h.shell 13440000 le_rfl] with n hn
  intro i
  apply lt_of_mul_lt_mul_left _ h.e.le
  have hu : P.β*P.g^2 ≤ 2 := h.ok.upper
  refine lt_of_le_of_lt ?_ (hn.1 i)
  nlinarith only [mul_le_mul_of_nonneg_left hu (floor_pos P c r m q).le]

theorem real_lower (i : Bool) :
    floorS P c r m q / P.β ≤
      liminf (fun n => stiffness (hub P r m q) n none P.β i) atTop := by
  have hb := isBoundedUnder_of_eventually_le (f:=atTop) (u:=fun n =>
    stiffness (hub P r m q) n none P.β i)
    (Eventually.of_forall fun n => (abs_le.mp (h.upper n i)).2)
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [h.shell 13440000 le_rfl] with n hn
  exact (div_le_iff₀ h.e).mpr ((hn.1 i).le.trans_eq (mul_comm ..))

theorem positive (i : Bool) :
    0 < liminf (fun n => stiffness (hub P r m q) n none P.β i) atTop :=
  (div_pos (floor_pos ..) h.e).trans_le (h.real_lower i)

end Window

end Track
end Plaquette
