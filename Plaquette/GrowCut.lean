module

public import Plaquette.LateCut
public import Plaquette.Twice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common stopping depth for an increasing range of the two harmonic windings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

def radius (m : ℕ) : ℝ := ((m:ℝ)+1)^2
def rim (m : ℕ) := 40000 * radius m
def boundary (d m : ℕ) := rim m * lengthR (levels d m)
def live (n d m : ℕ) := boundary d m ≤ side n

theorem radius_one (m : ℕ) : 1 ≤ radius m := by
  unfold radius
  exact one_le_pow₀ (by simp)

theorem rim_one (m : ℕ) : 1 ≤ rim m := by
  unfold rim; linarith [radius_one m]

theorem increasing (d : ℕ) (h : k ≤ m) : boundary d k ≤ boundary d m := by
  have hh : rim k ≤ rim m := by unfold rim radius; gcongr
  exact mul_le_mul hh (length_mono (levels_mono _ h)) (lengthR_pos _).le
    (zero_le_one.trans (rim_one _))

theorem cutoff (hd : 4003 ≤ lengthR d) (n : ℕ) : ∃ m, ¬ live n d m := by
  refine ⟨side n,fun h => ?_⟩
  have hh : (side n:ℝ) < lengthR (levels d (side n)) := by
    unfold lengthR; exact_mod_cast step_larger d hd (side n)
  exact (hh.trans_le (le_mul_of_one_le_left (lengthR_pos _).le (rim_one _))).not_ge h

open scoped Classical in
def depth (hd : 4003 ≤ lengthR d) (n : ℕ) := Nat.find (cutoff hd n) - 1

theorem active (hd : 4003 ≤ lengthR d) (h : live n d m) :
    m ≤ depth hd n ∧ live n d (depth hd n) ∧ (side n : ℝ) < boundary d (depth hd n + 1) := by
  classical
  have hs := Nat.find_spec (cutoff hd n)
  have hi : m < Nat.find (cutoff hd n) := by
    by_contra! hi
    exact hs ((increasing _ hi).trans h)
  unfold depth
  refine ⟨by omega,?_,?_⟩
  · by_contra hn
    exact Nat.find_min (cutoff hd n) (by omega : Nat.find (cutoff hd n)-1 < _) hn
  rw [Nat.sub_add_cancel (by omega)]
  exact lt_of_not_ge hs

theorem reach (d m : ℕ) : ∀ᶠ n : ℕ in atTop, live n d m := by
  obtain ⟨N,hN⟩ := exists_nat_gt (boundary d m)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.le.trans (by exact_mod_cast show N ≤ side n by unfold side;omega)

theorem deep (hd : 4003 ≤ lengthR d) : Tendsto (depth hd) atTop atTop := by
  exact tendsto_atTop.2 fun k => (reach d k).mono fun _ h => (active hd h).1

theorem live.short (h : live n d m) (hu : size u ≤ radius m) :
    lengthR (levels d m) ≤ side n ∧ shortBand n (levels d m) u := by
  have ht : belt u ≤ rim m := by
    change 20000*(size u + 1) ≤ 40000*radius m
    linarith [radius_one m]
  exact below.comply ((mul_le_mul_of_nonneg_right ht (lengthR_pos _).le).trans h)

end Horizon
end Plaquette
