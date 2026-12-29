module

public import Plaquette.BoughScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compatible patch sizes at all sufficiently large scales. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

theorem patch_from_speed (h : 0 < x) (hy : x^10*y = 1) (hx : x ≤ 1/4)
    (hk : x^4*(k:ℝ) < 1) :
    ∃ d : ℕ, k ≤ d ∧ 2*(d:ℝ)^2 < y ∧ 1 ≤ (d:ℝ)*x^4 := by
  let d := ⌈1 / x^4⌉₊
  have hl : 1 ≤ (d:ℝ)*x^4 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hu : (d:ℝ)*x^4 ≤ 2 := by
    have hv : (d:ℝ) < 1/x^4+1 := Nat.ceil_lt_add_one (by positivity)
    have hw := mul_lt_mul_of_pos_right hv (pow_pos h 4)
    rw [add_mul,div_mul_cancel₀ _ (pow_pos h 4).ne',one_mul] at hw
    linarith [pow_le_one₀ h.le (show x ≤ 1 by linarith) (n:=4)]
  have he : (k:ℝ) < d := (mul_lt_mul_iff_left₀ (pow_pos h 4)).mp (by linarith)
  refine ⟨d,Nat.le_of_lt (by exact_mod_cast he),?_,hl⟩
  rw [← mul_lt_mul_iff_right₀ (pow_pos h 10),hy]
  have ha : 0 ≤ (d:ℝ)*x^4 := by positivity
  have hb : ((d:ℝ)*x^4)^2*x^2 ≤ 2^2*(1/4:ℝ)^2 :=
    mul_le_mul (pow_le_pow_left₀ ha hu 2) (pow_le_pow_left₀ h.le hx 2)
      (sq_nonneg x) (by norm_num)
  linarith only [hb]

theorem patch_size (k : ℕ) : ∀ᶠ n in atTop, ∃ d : ℕ,
    k ≤ d ∧ 2*d^2 < side n ∧ 1 ≤ (d:ℝ)*speed n^4 := by
  have hh : Tendsto (fun n => speed n^4*(k:ℝ)) atTop (𝓝 0) := by
    simpa using (tends.pow 4).mul_const (k:ℝ)
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    tends.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn hm
  obtain ⟨d,hd,hl,hu⟩ := patch_from_speed (speed_pos n) (speed_id n) hm.le hn
  exact ⟨d,hd,by exact_mod_cast hl,hu⟩

theorem patch_cost {D : ℕ} {F : Seed.Coat.Errors n} {G : Seed.Coat.Errors m}
    {H : Seed.Coat.Errors D} (hf : Costed a F) (hg : Costed a G)
    (ha : Coarse.Choices.Big a) (hF : Consistent H F) (hG : Consistent H G)
    (hd : 8404 ≤ D) (hm : n ≤ m) (hl : 2*D^2 < side n) (hu : 1 ≤ (D:ℝ)*speed n^4) :
    |pressure a F - pressure a G| ≤ 67232*rentSum a*speed n^4 := by
  have hv : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine (match_pressure hf hg ha hF hG hd hl
    (lt_of_lt_of_le hl (Nat.add_le_add_right hm 4))).trans ?_
  rw [div_le_iff₀ hv, mul_assoc, mul_comm (speed n^4)]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (rentSum_pos _).le) hu

end Bough
end Plaquette
