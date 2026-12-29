module

public import Plaquette.DuplexLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Individual electronic winding coefficients and their pointwise limits. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology PairLimit Height Harmonic Flux Horizon SpinWave
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K L β a : ℝ} {n m : ℕ} {f g : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

def spot (w v : Winding) : ℝ := if v = w then 1 else 0

theorem spot_test (w : Winding) : UnitTest (spot w) := by
  intro v
  by_cases h : v = w <;> simp [spot,h]

theorem spot_sum (w : Winding) (f : Winding → ℝ) :
    (∑' v, spot w v * f v) = f w := by
  rw [tsum_eq_single w (fun v hv => by simp [spot,hv])]
  simp [spot]

def coeff (K : ℝ) (w : Winding) := mean K (spot w)

theorem coeff_eq (hK : 0 < K) (w : Winding) :
    coeff K w = profile K (0:Site 0) 0 w / theta K ^ 2 := by
  have hh := ((spot_test w).target hK (0:Site 0)).tsum_eq
  rw [spot_sum] at hh
  exact (eq_div_iff (pow_ne_zero 2 (theta_pos hK).ne')).mpr hh.symm

theorem target (hK : 0 < K) (hf : UnitTest f) :
    (∑' w, f w * coeff K w) = mean K f := by
  have hh := hf.target hK (0:Site 0)
  simp_rw [coeff_eq hK,← mul_div_assoc]
  rw [tsum_div_const,hh.tsum_eq,mul_div_cancel_right₀ _ (pow_ne_zero 2 (theta_pos hK).ne')]

theorem coeff_limit {κ : ℕ → ℝ} (hK : 0 < K)
    (hk : Tendsto κ atTop (𝓝 K)) (w : Winding) :
    Tendsto (fun n => coeff (κ n) w) atTop (𝓝 (coeff K w)) := by
  have ht : Tendsto (fun n => theta (κ n)) atTop (𝓝 (theta K)) := by
    refine tendsto_tsum_of_dominated_convergence (single_sum (K:=2*K) (by positivity))
      (single_limit hK hk) ?_
    filter_upwards [hk.eventually (Ioo_mem_nhds hK (by linarith : K < 2*K))] with n hn j
    rw [Real.norm_eq_abs,abs_of_pos (single_pos _ _)]
    exact single_mono hn.1 hn.2.le j
  by_cases hw : w ∈ Set.range twice
  · obtain ⟨v,rfl⟩ := hw
    have he (x : ℝ) : coeff x (twice v) = shape x v / theta x ^ 2 := by
      unfold coeff mean
      rw [tsum_eq_single v (fun z hz => by simp [spot,twice_inj.ne hz])]
      simp [spot]
    simp_rw [he,shape]
    exact ((single_limit hK hk _).mul (single_limit hK hk _)).div (ht.pow 2)
      (pow_ne_zero 2 (theta_pos hK).ne')
  have he (x : ℝ) : coeff x w = 0 := by
    have hz (v : Winding) : twice v ≠ w := fun h => hw ⟨v,h⟩
    simp [coeff,mean,spot,hz]
  simp_rw [he]
  exact tendsto_const_nhds

end Slope
end Plaquette
