module

public import Plaquette.BoughReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A comparison patch and a real sampling step compatible with a shrinking analytic disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

def speed (n : ℕ) := (side n:ℝ)^(-(1/10:ℝ))
def twiceBox (n : ℕ) := 2*n+4
def ratio := (2:ℝ)^(-(1/10:ℝ))

theorem speed_pos (n : ℕ) : 0 < speed n := Real.rpow_pos_of_pos (side_positive n) _
theorem decreasing (h : n ≤ m) : speed m ≤ speed n :=
  Real.rpow_le_rpow_of_nonpos (side_positive n) (by exact_mod_cast Nat.add_le_add_right h 4)
    (by norm_num)

theorem tends : Tendsto speed atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (side n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp ht

theorem speed_id (n : ℕ) : speed n ^ 10 * (side n:ℝ) = 1 := by
  rw [speed,← Real.rpow_mul_natCast (side_positive _).le,
    show -(1/10:ℝ)*(↑(10:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,
    inv_mul_cancel₀ (side_positive _).ne']

theorem twice_speed (n : ℕ) : speed (twiceBox n) = ratio * speed n := by
  have hs : side (twiceBox n) = 2 * side n := by unfold side twiceBox;omega
  rw [speed,hs,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (side_positive _).le]
  rfl

theorem ratio_pos : 0 < ratio := Real.rpow_pos_of_pos (by norm_num) _
theorem ratio_lt : ratio < 1 := by
  rw [ratio,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))

theorem twice_lt (n : ℕ) : n < twiceBox n := by unfold twiceBox;omega
theorem below (hm : m ≤ twiceBox n) : ratio * speed n ≤ speed m := by
  rw [← twice_speed]
  exact decreasing hm

end Bough
end Plaquette
