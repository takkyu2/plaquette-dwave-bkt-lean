module

public import Plaquette.WaveDecay
public import Plaquette.WaveSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Use the same width for the two response entries and the entire finite correlation kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {X : Type} {n : ℕ} {V : Boxes X} {F : ℕ → Bool → ℝ} {β c : ℝ} {κ : ℕ → ℝ}

def Fit (V : Boxes X) (F : ℕ → Bool → ℝ) (β c t : ℝ) (n : ℕ) (K : ℝ) :=
  c ≤ K ∧ K ≤ 4000*c ∧ Bounds V n K ∧
  ∀ b, |β*F n b - variance K| ≤ 5*t*variance K

theorem slope (h : ∀ᶠ n in atTop, Bounds V n (κ n)) (x y : ∀ n, Site n) (a : ℕ → X)
    (hd : Tendsto (fun n => R (x n-y n)) atTop atTop) :
    Tendsto (fun n => ratio (R (x n-y n)) (V n (a n) (x n) (y n)) - eta (κ n)) atTop (𝓝 0) := by
  refine ratio_limit hd ?_
  filter_upwards [h,hd.eventually (eventually_gt_atTop 0)] with n hn hh
  exact hn _ _ (fun h => by simp [h,R_zero] at hh) _

theorem fitting (hc : 1344000 ≤ c)
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K, Fit V F β c t n K) :
    ∃ κ, Coupled κ V F β c := by
  obtain ⟨ε,κ,hε,hh⟩ := select h
  refine ⟨κ,hh.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1⟩,?_,
    slope (hh.mono fun _ hn => hn.2.2.1)⟩
  intro b
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hz : Tendsto (fun n => 5 * |ε n| * (5000*c)) atTop (𝓝 0) := by
    simpa using (hε.abs.const_mul 5).mul_const (5000*c)
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hz
  filter_upwards [hh] with n hn
  have hk := hc.trans hn.1
  have hv := Horizon.variance_near hk
  refine (hn.2.2.2 b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 5))
    (by linarith [hn.2.1]) (by linarith [hv.1]) (by positivity))

end SpinWave
end Plaquette
