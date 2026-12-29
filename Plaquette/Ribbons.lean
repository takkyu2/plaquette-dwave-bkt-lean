module

public import Plaquette.PressPad
public import Plaquette.River
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Overlap of all planar trial currents, including the last wrapped expansion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


theorem mean_cap (x : Cycle d) (k : ℕ) (z : Cycle d) :
    meanLine x k z ≤ (size d k)⁻¹ := by
  have he := inv_anti₀ (size_pos d k) (size_mono (Nat.le_succ k))
  unfold meanLine
  linarith only [rho_cap x k z,rho_cap x (k+1) z,he]

theorem mean_pos (x : Cycle d) (k : ℕ) (z : Cycle d) :
    0 ≤ meanLine x k z := div_nonneg (add_nonneg (rho_pos ..) (rho_pos ..)) (by norm_num)

theorem mean_mass (x : Cycle d) (k : ℕ) : ∑ z, meanLine x k z = 1 := by
  simp only [meanLine,← Finset.sum_div,sum_add_distrib,rho_sum]; norm_num

theorem shared_mean (x : Cycle d) (j k : ℕ) :
    (∑ z, meanLine x j z * meanLine x k z) ≤ (size d k)⁻¹ := by
  have he := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (mean_cap x k z) (mean_pos x j z)
  rwa [← Finset.sum_mul,mean_mass,one_mul] at he

theorem shared_fans (x : Board d) (hj : j ≤ k) (hk : k ≤ d) :
    action (fans x j) (fans x k) ≤ share j k * (2*(size d k)⁻¹) := by
  have hp (u : Cycle d) : 0 ≤ ∑ i, send u j i * send u k i := by
    rw [send_dot u hj hk]
    have ht := pref_pos d j
    have hh := pref_pos d k
    positivity
  have hh (u v : Cycle d) := mul_le_mul (send_cap u hj hk) (shared_mean v j k)
    (sum_nonneg fun i _ => mul_nonneg (mean_pos ..) (mean_pos ..)) ((hp u).trans (send_cap u hj hk))
  rw [action,Fin.sum_univ_two]
  simp only [fans,Matrix.cons_val_zero,Matrix.cons_val_one,field_inner]
  linarith only [hh (x 0) (x 1),hh (x 1) (x 0)]

theorem action_add (X Y Z : Pipes d) : action (X+Y) Z = action X Z + action Y Z := by
  simp only [action,inner,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem action_next (X Y : Pipes d) :
    action (X+Y) (X+Y) = action X X + 2*action X Y + action Y Y := by
  have hh : ∀ U V : Pipes d, action U V = action V U :=
    fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [action_add,hh X (X+Y),hh Y (X+Y),action_add,action_add,hh Y X]
  ring

theorem action_sum (F : ℕ → Pipes d) (W : Pipes d) (k : ℕ) :
    action (∑ j ∈ range k, F j) W = ∑ j ∈ range k, action (F j) W := by
  induction k with
  | zero => simp [action,inner]
  | succ k ih => rw [sum_range_succ,sum_range_succ,action_add,ih]

end Sheet

end Crystal
end Plaquette
