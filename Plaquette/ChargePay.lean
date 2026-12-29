module

public import Plaquette.HeightPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite range screening retains total charge. This gives uniform suppression even when the covariance has additional zero modes. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}
theorem slice_pay (j : ℕ) (f : Face n) :
    (spanR j:ℝ)^2/8 * ((blur n j *ᵥ f) ⬝ᵥ (blur n j *ᵥ f)) ≤ f ⬝ᵥ (slice n j *ᵥ f) := by
  rw [slice,kernel_quad,coeff_energy,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [blur,coeff_at,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_band (level_band i) j).1 (sq_nonneg _)

theorem slice_nn (j : ℕ) (f : Face n) : 0 ≤ f ⬝ᵥ (slice n j *ᵥ f) :=
  le_trans (mul_nonneg (by positivity) (size_pos _)) (slice_pay j f)

theorem heat_step (n j : ℕ) :
    blur n j - blur n (j+1) = lap n * slice n j := by
  unfold blur slice
  rw [← kernel_sub,← kernel_lap,← kernel_mul]
  simp only [splitting]

theorem early_step (n j : ℕ) : early n (j+1) = early n j + slice n j := sum_range_succ _ j

theorem keeps (n j : ℕ) : 1 - lap n * early n j = blur n j := by
  induction j with
  | zero => simp [early,blur,start_pass,kernel_const]
  | succ j ih =>
    rw [early_step,mul_add,← sub_sub,ih,← heat_step,sub_sub_cancel]

theorem lap_uniform (n : ℕ) : lap n *ᵥ (1 : Face n) = 0 := by
  funext x
  rw [lap_at]; simp [two_mul]

theorem preserves (j : ℕ) (f : Face n) : ∑ x, (blur n j *ᵥ f) x = ∑ x, f x := by
  suffices h : (1 : Face n) ⬝ᵥ (blur n j *ᵥ f) = (1 : Face n) ⬝ᵥ f by
    simpa [dotProduct] using h
  rw [← keeps,sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,
     dotProduct_mulVec,← mulVec_transpose,(lap_symm n).eq,lap_uniform,zero_dotProduct,sub_zero]

theorem Within.mass {o : Site n} {r : ℕ} {f : Face n} (h : Within o r f) :
    (∑ x, f x)^2 ≤ (2*(r:ℝ)+1)^2 * (f ⬝ᵥ f) := by
  let k : Site n → ℝ := fun x => if x-o ∈ ball n r then 1 else 0
  have hb : ∑ x, k x^2 ≤ (2*(r:ℝ)+1)^2 := by
    have h' := Equiv.sum_comp (Equiv.subRight o)
      (fun z => if z ∈ ball n r then (1:ℝ) else 0)
    change (∑ x, if x-o ∈ ball n r then (1:ℝ) else 0) = _ at h'
    simp only [k,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),h',
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ball_card n r
  have he : (∑ x, f x) = ∑ x, k x * f x := by
    refine sum_congr rfl fun x _ => ?_
    dsimp [k]
    split
    · simp
    · next ht => simp [ball] at ht; simp [h _ ht]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ k f).trans ?_
  rw [← size_eq f]
  exact mul_le_mul_of_nonneg_right hb (size_pos f)

theorem net_cost (j : ℕ) (a : ℕ) {o : Site n} {f : Face n}
    (h : Within o (a*spanR j) f) :
    (∑ x, f x)^2 ≤ 8*(2*(a:ℝ)+25)^2 * (f ⬝ᵥ (slice n j *ᵥ f)) := by
  rw [← preserves j f]
  refine ((blur_local n j h).mass).trans ?_
  have hr : 1 ≤ (spanR j:ℝ) := by exact_mod_cast span_pos j
  push_cast
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 2*((a:ℝ)*spanR j+12*spanR j)+1 ≤ (2*a+25)*spanR j by linarith) 2)
    (size_pos _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slice_pay j f)
    (show 0 ≤ 8*(2*(a:ℝ)+25)^2 by positivity))
  exact le_of_eq (by ring)

end Height
end Plaquette
