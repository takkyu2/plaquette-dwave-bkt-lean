module

public import Plaquette.AirGerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real algebra, division and positive square roots in the one-cell extension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

variable {a b s t : ℝ} {h k : ℝ → ℝ}

theorem Germ.add (hh : Germ a h) (hk : Germ a k) :
    Germ a (fun t => h t + k t) := by
  obtain ⟨F,hf,he⟩ := hh
  obtain ⟨G,hg,hu⟩ := hk
  refine ⟨fun z => F z + G z,(hf.and hg).mono fun _ h => h.1.add h.2,?_⟩
  filter_upwards [he,hu] with t ht hu
  rw [ht,hu,Complex.ofReal_add]

theorem Germ.mul (hh : Germ a h) (hk : Germ a k) :
    Germ a (fun t => h t * k t) := by
  obtain ⟨F,hf,he⟩ := hh
  obtain ⟨G,hg,hu⟩ := hk
  refine ⟨fun z => F z * G z,(hf.and hg).mono fun _ h => h.1.mul h.2,?_⟩
  filter_upwards [he,hu] with t ht hu
  rw [ht,hu,Complex.ofReal_mul]

theorem Germ.sub (hh : Germ a h) (hk : Germ a k) :
    Germ a (fun t => h t - k t) := by
  obtain ⟨F,hf,he⟩ := hh
  obtain ⟨G,hg,hu⟩ := hk
  refine ⟨fun z => F z - G z,(hf.and hg).mono fun _ h => h.1.sub h.2,?_⟩
  filter_upwards [he,hu] with t ht hu
  rw [ht,hu,Complex.ofReal_sub]

theorem Germ.sq (hh : Germ a h) : Germ a (fun t => h t ^2) := by simpa only [pow_two] using hh.mul hh

theorem Germ.neg (hh : Germ a h) : Germ a (fun t => -h t) := by
  simpa using (Germ.const 0).sub hh

theorem Germ.inv (hh : Germ a h) (h₀ : h a ≠ 0) : Germ a (fun t => (h t)⁻¹) := by
  obtain ⟨F,hf,he⟩ := hh
  have h₁ : F 0 ≠ 0 := by
    have hx : F 0 = (h a:ℂ) := by simpa using he.self_of_nhds
    rw [hx];exact_mod_cast h₀
  refine ⟨fun z => (F z)⁻¹,?_,?_⟩
  · filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually_ne h₁] with z hz hn
    exact hz.inv hn
  filter_upwards [he] with t ht
  rw [ht,Complex.ofReal_inv]

theorem Germ.sqrt (hh : Germ a h) (h₀ : 0 < h a) : Germ a (fun t => Real.sqrt (h t)) := by
  obtain ⟨F,hf,he⟩ := hh
  have hp : 0 < (F 0).re := by
    have hx : F 0 = (h a:ℂ) := by simpa using he.self_of_nhds
    rwa [hx,Complex.ofReal_re]
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), 0 < (F z).re :=
    (Complex.continuous_re.continuousAt.comp hf.self_of_nhds.continuousAt).eventually (lt_mem_nhds hp)
  refine ⟨fun z => F z ^ (↑(1/2:ℝ):ℂ),?_,?_⟩
  · filter_upwards [hf,hu] with z hz hn
    exact hz.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hn))
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [he,hc.eventually hu] with t ht hn
  have hv : 0 < h (a+t) := by simpa [ht] using hn
  rw [ht,Real.sqrt_eq_rpow,Complex.ofReal_cpow hv.le]

theorem Germ.bessel (hh : Germ a h) : Germ a (fun t => Circle.I (h t) 0) := by
  obtain ⟨M,_,hm⟩ := hh.hold
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hm).exists
  exact Holds.germ (center h) hr

end Air
end Plaquette
