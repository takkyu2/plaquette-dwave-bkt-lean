module

public import Plaquette.GrowDust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Vanishing errors in total mass and second moments, with explicit control independent of the two marked sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

variable {A : ℝ} {f : Winding → ℝ}

theorem charge_exact (i : Bool) : Summable (fun w => square i w * shell w) :=
  Summable.of_nonneg_of_le (fun w => mul_nonneg (sq_nonneg _) (shell_pos _).le)
    (fun w => charge w i) ((shell_sum (s:=1/2) (by norm_num)).mul_left _).summable

theorem toll_sum (p A : ℝ) (n : ℕ) : Summable (toll p A n) := by
  refine Summable.of_nonneg_of_le (toll_nn p A n) ?_
    ((shell_sum (s:=1) (by norm_num)).mul_left ((side n:ℝ)^2 * leak p n + |A|)).summable
  intro w
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact add_le_add_right (by split <;> simp) _

theorem small (hs : Summable (fun w => f w * shell w)) (hf : ∀ w, 0 ≤ f w) (p A : ℝ) :
    Tendsto (fun n => ∑' w, f w * toll p A n w) atTop (𝓝 0) := by
  have he := goes_away p 2
  have hp (w : Winding) : Tendsto (fun n => f w * toll p A n w) atTop (𝓝 0) := by
    have h := (he.mul_const (shell w)).const_mul (f w)
    rw [zero_mul,mul_zero] at h
    refine h.congr' ((reaches w).mono fun n hn => ?_)
    dsimp only
    rw [toll,ite_eq_left hn,add_zero]
  rw [show (0:ℝ) = ∑' _ : Winding, (0:ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left (1+|A|)) hp ?_
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with n hn w
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf _) (toll_nn ..)),toll,mul_left_comm (f w)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hf _) (shell_pos _).le)
  exact add_le_add hn (by split <;> simp)

theorem disappears (p A : ℝ) : Tendsto (fun n => ∑' w, toll p A n w) atTop (𝓝 0) := by
  simpa using small (f:=fun _ => 1) (by
    simpa only [one_mul,shell] using (shell_sum (s:=1) (by norm_num)).summable)
    (fun _ => zero_le_one) p A

theorem fades (p A : ℝ) (i : Bool) :
    Tendsto (fun n => ∑' w, square i w * toll p A n w) atTop (𝓝 0) :=
  small (charge_exact _) (fun _ => sq_nonneg _) p A

end Horizon
end Plaquette
