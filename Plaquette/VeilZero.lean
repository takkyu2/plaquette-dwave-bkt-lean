module

public import Plaquette.VeilPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume factor times the small probability bound is harmless. Applying the combinatorial estimate does not require a probability measure. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

theorem lose (n : ℕ) :
    ∑ A ∈ (univ : Part n).powerset.erase ∅, weight cap A ≤ loss n := by
  have h := all_weight n
  rw [← sum_erase_add _ _ (show ∅ ∈ (univ : Part n).powerset by simp),
    show weight cap (∅: Part n) = 1 by simp [weight,keep_unit]] at h
  exact le_sub_iff_add_le.mpr h

theorem loss_pos (n : ℕ) : 0 ≤ loss n := by
  have := leak_pos
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by unfold volume;positivity))

theorem vanishes : Tendsto loss atTop (𝓝 0) := by
  have hs : Tendsto side atTop atTop := tendsto_add_atTop_nat 4
  have hp := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).comp hs
  have hv : Tendsto volume atTop (𝓝 0) := by
    have he (n : ℕ) : volume n = ((4 * leak) * ((side n:ℝ)^2 * (1/2)^side n)) := by
      rw [volume,card_bond,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,div_pow,one_pow]
      ring
    simpa only [funext he,mul_zero,Function.comp_def] using hp.const_mul (4 * leak)
  unfold loss
  simpa using hv.rexp.sub_const 1

def stains (j : Current n) : Part n := univ.filter fun e => ¬ Even (j e)
@[simp] theorem stain_iff : e ∈ stains j ↔ ¬ Even (j e) := by simp [stains]

def char (A U : Part n) : ℂ := Odd.parity A U

theorem select (A U : Part n) :
    mob (char A) U = if U ⊆ A then (-2:ℂ)^U.card else 0 := by
  have hh : mob (char A) U = Beads.correction (fun _ => 1)
      (fun S => ∏ e ∈ S, (Odd.tag A e:ℂ)) U := by
    apply mob_congr
    intro S _
    simp [char,Odd.parity,Beads.pad]
  rw [hh,Beads.toggle]
  by_cases h : U ⊆ A
  · rw [ite_eq_left h,← prod_const]
    exact prod_congr rfl fun e he => by norm_num [Odd.tag,h he]
  rw [ite_eq_right h]
  obtain ⟨e,he,ha⟩ := not_subset.mp h
  exact prod_eq_zero he (by simp [Odd.tag,ha])

end Veil
end Plaquette
