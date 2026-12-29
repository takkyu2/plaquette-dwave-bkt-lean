module

public import Plaquette.TileTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One-dimensional estimates used in all marked shifts. The inverse is taken at the physical width only. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def base (a : ℝ) := Theta.bell (Theta.target a)
def inverse (a : ℝ) (i : ℕ) := Theta.inverse (Theta.target a) i
def rent (a : ℝ) := Theta.inverseCost (Theta.low a)
def rate (a : ℝ) := Circuit.decay a
def small (a : ℝ) := 1 / (10^17 * (Circuit.ramp a)^2 * boost a ^ 2 * rent a)

variable (ha : Big a)
include ha

theorem prices : 0 < rate a ∧ rate a ≤ Theta.target a ∧ Theta.target a ≤ 6 := by
  obtain ⟨hp,hh⟩ := Circuit.decay_mem ha
  refine ⟨hp,hh.trans (Theta.Width.start ha), (Theta.Width.stop ha).trans ?_⟩
  have := ha.pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ha.two]

omit ha in
theorem rent_pos (a : ℝ) : 0 < rent a := by unfold rent Theta.inverseCost;positivity

theorem small_pos : 0 < small a := by
  have := rent_pos a
  have := ha.pos
  unfold small Circuit.ramp Choices.weight boost
  positivity

theorem base_bound (k : ℤ) : |base a k| ≤ Theta.toll (-(rate a)) k :=
  Circuit.bell_drop (prices ha).1.le (prices ha).2.1 _

theorem inverse_bill (i : ℕ) :
    Theta.price (rate a) (Theta.breadth i) (inverse a i) ≤ rent a :=
  Theta.inverse_cost (Theta.Width.low_pos ha) (Theta.Width.low_small ha)
    ⟨Theta.Width.start ha,(prices ha).2.2⟩ _

def undo (a : ℝ) (i : ℕ) := Theta.con (Theta.breadth i) (inverse a i) (base a)
theorem undo_bound (i : ℕ) (k : ℤ) :
    |undo a i k| ≤ rent a * Theta.toll (-(rate a)) k :=
  (Circuit.con_drop (prices ha).1.le (prices ha).2.1 _ _ k).trans
    (mul_le_mul_of_nonneg_right (inverse_bill ha _) (Theta.toll_pos ..).le)

theorem undo_limit (k : ℤ) : Tendsto (fun i => undo a i k) atTop (𝓝 (Theta.point k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ (Theta.inverse_limit (Theta.Width.low_pos ha))
  intro i
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact Theta.inverse_error (Theta.Width.low_pos ha) (Theta.Width.low_small ha)
    ⟨Theta.Width.start ha,(prices ha).2.2⟩ i k

end Coat

end Seed
end Plaquette
