module

public import Plaquette.TraceSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Product bounds and the derivative estimates for a dyadic increment and its smoothing polynomial. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {j : ℕ} {M N : ℝ} {p q : ℝ → ℝ}

theorem Smooth.double (hp : Smooth p j M) (hq : Smooth q j N) (hr : spanR j ≤ side n)
    {is : List Bool} (hk : is.length ≤ 10) (x y : Site n) :
    (spanR j:ℝ)^(is.length+2) *
      |derivs is (kernel n (fun t => p t*q t) *ᵥ dot y) x| ≤ 400*3^is.length*M*N := by
  rw [kernel_mul,← mulVec_mulVec]
  have hM := hp.nonneg
  have hN := hq.nonneg
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs,← pow_mul,mul_comm (is.length+2),pow_mul,pow_succ,mul_comm
    (((spanR j:ℝ)^2)^(is.length+1)),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hp.site hr hk (kernel n q *ᵥ dot y) x)
    (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hq.delta hr y) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (3:ℝ),mul_comm is.length 2,pow_mul]
  ring

def halfP (t : ℝ) (j : ℕ) := low t j ^ 6
def halfS (t : ℝ) (j : ℕ) :=
  (spanR j:ℝ)^2/8 * low t j ^ 7 * ∑ i ∈ range 12, mask t j ^ i

theorem halfP_bound (j : ℕ) : Smooth (fun t => halfP t j) j 1 := by
  intro x hx
  change |halfP x j| ≤ _
  rw [halfP,abs_of_nonneg (pow_nonneg (zoom hx j).1.1 _),one_mul]

theorem halfS_bound (j : ℕ) : Smooth (fun t => halfS t j) j (2*(spanR j:ℝ)^2) := by
  intro x hx
  obtain ⟨⟨h,h'⟩,a,b⟩ := zoom hx j
  have hn : 0 ≤ ∑ i ∈ range 12, mask x j ^ i := sum_nonneg fun i _ => pow_nonneg a i
  have ht : (∑ i ∈ range 12, mask x j ^ i) ≤ 12 := by
    simpa using sum_le_sum (s:=range 12) (f:=fun i => mask x j ^ i)
      (g:=fun _ => (1:ℝ)) (fun i _ => pow_le_one₀ a b)
  change |halfS x j| ≤ _
  rw [halfS,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hv := pow_le_pow_of_le_one h h' (show 6 ≤ 7 by decide)
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (spanR j:ℝ)),
    show 0 ≤ (spanR j:ℝ)^2 * low x j ^ 6 by positivity]

theorem blur_bound (hr : spanR j ≤ side n) {is : List Bool} (hk : is.length ≤ 10)
    (x y : Site n) :
    (spanR j:ℝ)^(is.length+2)*|derivs is (blur n j *ᵥ dot y) x| ≤ 400*3^is.length := by
  have he := (halfP_bound j).double (halfP_bound j) hr hk x y
  simpa only [blur,pass,halfP,← pow_add,show 6+6=12 by decide,mul_one] using he

theorem slice_bound (hr : spanR j ≤ side n) {is : List Bool} (hk : is.length ≤ 10)
    (x y : Site n) :
    (spanR j:ℝ)^is.length*|derivs is (slice n j *ᵥ dot y) x| ≤ 800*3^is.length := by
  have he := (halfS_bound j).double (halfP_bound j) hr hk x y
  have hh (x : ℝ) : halfS x j * halfP x j = shell x j := by
    unfold halfS halfP shell
    ring
  simp only [hh,mul_one] at he
  have hs : 0 < (spanR j:ℝ) := by exact_mod_cast span_pos j
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [pow_add] at he
  unfold slice
  linarith only [he]

end Height
end Plaquette
