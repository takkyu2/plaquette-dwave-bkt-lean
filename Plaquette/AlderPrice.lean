module

public import Plaquette.AlderMass
public import Plaquette.SwellObs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An error bound uniform in the insertion amplitude. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


open Horizon PairLimit
variable {K M p α b : ℝ}

theorem total_cap (hb : 0 ≤ b) (hu : b ≤ 2*α) :
    Horizon.total p M b n ≤ Horizon.total p M (2*α) n := by
  have hp : 0 ≤ Harmonic.scalePrice p :=
    div_nonneg (Harmonic.grant_pos _).le (Real.exp_pos _).le
  have hs : 0 ≤ allowance p M b := add_nonneg hp (mul_nonneg hb (Real.exp_pos _).le)
  apply (Horizon.toll_sum _ _ _).tsum_le_tsum _ (Horizon.toll_sum _ _ _)
  intro w
  unfold Horizon.toll
  apply mul_le_mul_of_nonneg_right _ (Horizon.shell_pos _).le
  apply add_le_add le_rfl
  split
  · exact le_rfl
  rw [abs_of_nonneg hs]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le))
    (le_abs_self _)

structure Prepared (p M α t : ℝ) (n : ℕ) : Prop where
  free : leak p n < 1
  tail : Horizon.total p M (2*α) n ≤ α*t
  close : deviation (2*t) (leak p n) ≤ 3*t

theorem prepared (p M : ℝ) (ha : 0 < α) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, Prepared p M α t n := by
  have hl : Tendsto (leak p) atTop (𝓝 0) := by simpa using goes_away p 0
  have hu : Tendsto (fun n => deviation (2*t) (leak p n)) atTop (𝓝 (2*t)) := by
    simpa [deviation] using ((hl.const_add 1).const_mul (2*t)).add hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),
    (total_zero p M (2*α)).eventually (ge_mem_nhds (mul_pos ha ht)),
    hu.eventually (ge_mem_nhds (by linarith : 2*t<3*t))] with n h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem mass_lower (hk : 1344000 ≤ K) (x y : Site n) : 1/2 ≤ Horizon.mass K x y := by
  linarith [(mass_near (by linarith : 1000 ≤ K) x y).1,theta_sq hk]

theorem normalized {f : Winding → ℝ} {A : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ α)
    (h : Prepared p M α t n) (hk : 1344000 ≤ K)
    (hb : 0 ≤ b) (hu : b ≤ 2*α)
    (hc : Close p M b (2*t) K x y f) (hf : HasSum f A) :
    |Horizon.gain K x y*A/Horizon.mass K x y-b| ≤ 8*α*t := by
  have h₁ := mass_lower hk x y
  have h₂ : 0 < Horizon.mass K x y := by linarith
  rw [div_sub' h₂.ne',mul_comm (Horizon.mass K x y) b,abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  refine (hc.mass_error (by linarith) hf).trans ?_
  have hz := (total_cap hb hu).trans h.tail
  have he : b*deviation (2*t) (leak p n) ≤ 2*α*(3*t) :=
    (mul_le_mul_of_nonneg_left h.close hb).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  linarith only [hz,mul_le_mul_of_nonneg_right he h₂.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ α*t by positivity)]

end Alder
end Plaquette
