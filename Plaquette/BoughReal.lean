module

public import Plaquette.BoughLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An analytic ratio bound supplies a real derivative and a uniform second order error. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

def normLog (V : ℝ) (f : ℝ → ℝ) := fun u => Real.log (f u) / V

theorem abs_small (hr : 0 < R) : ∀ᶠ t : ℝ in 𝓝 0, |t| < R := by
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  simpa [mem_ball,Real.dist_eq] using ht

theorem real_data (hr : 0 < R)
    (hf : ∀ t : ℝ, |t| < R → 0 < f t) (hd : DifferentiableOn ℂ F (disk R))
    (h₀ : F 0 = 0) (he : ∀ t : ℝ, |t| < R → Complex.exp (F t) = ↑(f t / f 0)) :
    Cloud.RealGerm F ∧ ∀ t : ℝ, |t| < R → (F t).re = Real.log (f t) - Real.log (f 0) := by
  have hx := hf 0 (by simpa)
  constructor
  · have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    have hc := Cloud.cut (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt
    filter_upwards [ht.eventually hc,abs_small hr] with t hh hm
    rw [h₀,sub_zero,he t hm,← Complex.ofReal_log (div_pos (hf t hm) hx).le] at hh
    exact congrArg Complex.im hh.symm
  intro t ht
  have hv := hf t ht
  rw [← Real.log_exp (F t).re,← Complex.norm_exp,he t ht,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hv hx),Real.log_div hv.ne' hx.ne']

theorem real_sample (hr : 0 < R) (hv : 0 < V) (hm : 0 < M)
    (hf : ∀ t : ℝ, |t| < R → 0 < f t) (hd : DifferentiableOn ℂ F (disk R))
    (h₀ : F 0 = 0) (he : ∀ t : ℝ, |t| < R → Complex.exp (F t) = ↑(f t / f 0))
    (hu : ∀ z ∈ disk R, (F z).re ≤ M*V) :
    ∃ q, HasDerivAt (normLog V f) q 0 ∧ Sample R M q (normLog V f) := by
  obtain ⟨hg,hg'⟩ := real_data hr hf hd h₀ he
  have hs := shelf hr (mul_pos hm hv) hd h₀ hu hg
  refine ⟨_,?_,shelf_sample hr hv hs h₀ (fun t ht => ?_)⟩
  · have hh : HasDerivAt F (deriv F 0) ↑(0:ℝ) := by
      rw [Complex.ofReal_zero]
      exact (hd.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
    refine ((hh.real_of_complex.div_const V).add_const (normLog V f 0)).congr_of_eventuallyEq ?_
    filter_upwards [abs_small hr] with t ht
    simp only [normLog,hg' t ht,sub_div,sub_add_cancel]
  rw [hg' t ht,normLog,normLog,← sub_div,div_mul_cancel₀ _ hv.ne']

theorem pair_sample {u : ℝ → ℂ} (hr : 0 < R) (hv : 0 < V) (hm : 0 < M)
    (hf : ∀ t : ℝ, |t| < R → 0 < f t) (hl : L ≤ Real.exp (M*V))
    (hp : Air.Pair R L b (fun t => ↑(f t)) u) :
    ∃ q, HasDerivAt (normLog V f) q 0 ∧ Sample R M q (normLog V f) := by
  obtain ⟨F,G,he,_,hh⟩ := hp
  have hz : F 0 = ↑(f 0) := by simpa using he.2 0 (by simpa)
  have hv' : 0 < ‖F 0‖ := by rw [hz,Complex.norm_real];exact norm_pos_iff.mpr (hf _ (by simpa)).ne'
  have hn : ∀ z ∈ disk R, F z ≠ 0 := by
    intro z hm h
    have := (hh z hm).1
    rw [h,norm_zero,mul_zero] at this
    exact hv'.not_ge this
  obtain ⟨g,hg,ho,hh'⟩ := Cloud.takeLog hr he.1 hn
  refine real_sample hr hv hm hf hg ho (fun t ht => ?_) (fun z hz' => ?_)
  · have hu : (t:ℂ) ∈ disk R := mem_ball_zero_iff.mpr (by simpa using ht)
    rw [hh' _ hu,he.2 t ht,hz,Complex.ofReal_div]
  rw [← Real.exp_le_exp,← Complex.norm_exp,hh' z hz',norm_div,div_le_iff₀ hv']
  exact (hh z hz').2.1.trans (mul_le_mul_of_nonneg_right hl hv'.le)

end Bough
end Plaquette
