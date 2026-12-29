module

public import Plaquette.RiverTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cancel the common unnormalized mass using a one-sided electronic upper bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace River
open Filter Topology Harmonic Horizon PairLimit Brook
variable {n d j : ℕ} {u w : Winding} {U V ε a z : ℝ}
  {K M p α b t L : ℝ} {x y : Site n} {i : Bool}
  {f g : Winding → ℝ} {A B C D F G : ℝ}

def allowance (p M : ℝ) (n : ℕ) := (scale n + M)*error p n * grant p

theorem allowance_zero (p M : ℝ) : Tendsto (allowance p M) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=price p*all*grant p)).div_atTop scale_infty
  have hv := (tendsto_const_nhds (x:=M*price p*all*grant p)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp scale_infty)
  have hh := he.add hv
  rw [add_zero] at hh
  refine hh.congr (fun n => ?_)
  have hp := scale_pos n
  simp only [Function.comp_apply,allowance,error,loss]
  field_simp

theorem split (ha : 0 < A) (ha' : A ≤ grant p)
    (hf : |F/A-G/B| ≤ error p n) (hd : |1/A-1/B| ≤ error p n)
    (hb : 0 ≤ b) (hb' : b ≤ scale n) (hg : |b*G| ≤ M) :
    |b*F-b*G| ≤ allowance p M n := by
  have he : b*F-b*G = (b*(F/A-G/B) - (b*G)*(1/A-1/B))*A := by
    rw [sub_mul, mul_assoc,sub_mul,div_mul_cancel₀ _ ha.ne',mul_assoc (b*G),sub_mul,
      div_mul_cancel₀ _ ha.ne']
    ring
  rw [he,abs_mul,abs_of_pos ha,allowance,add_mul]
  refine mul_le_mul ?_ ha' ha.le ?_
  · refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hb]
    exact add_le_add
      (mul_le_mul hb' hf (abs_nonneg _) (scale_pos n).le)
      (mul_le_mul hg hd (abs_nonneg _) ((abs_nonneg _).trans hg))
  exact add_nonneg (mul_nonneg (scale_pos n).le (err_nn ..))
    (mul_nonneg ((abs_nonneg _).trans hg) (err_nn ..))

theorem gain_bound (hk : 134400000 ≤ K) (x y : Site n) :
    gain K x y ≤ scale n := by
  have hs : (1:ℝ) + R (x-y) ≤ side n := by
    exact_mod_cast show 1 + R (x-y) ≤ side n by
      have := R_size (x-y); unfold side at *; omega
  rw [gain,scale,Real.rpow_def_of_pos (Flux.side_pos _),Real.exp_le_exp,
    div_le_iff₀ (by linarith)]
  refine (Height.resistance_upper x y).trans ?_
  rw [mul_assoc, mul_comm (2688000:ℝ)]
  exact mul_le_mul (Real.log_le_log (by positivity) hs) (by linarith)
    (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (R (x-y))]))

end River
end Plaquette
