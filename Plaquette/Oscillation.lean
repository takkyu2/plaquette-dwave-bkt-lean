module

public import Plaquette.Fold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A periodic semiconvex function has uniformly controlled increments.
Apply the midpoint inequality at a maximizer of the deviation from a parabola. -/
@[expose] public section
noncomputable section
open Set
namespace Plaquette
namespace Flux

def lowerCurvature (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ t s, 2 * f t - f (t+s) - f (t-s) ≤ (s^2/2) * p

theorem parabola {f : ℝ → ℝ} {p P : ℝ} (hf : Continuous f)
    (hp : 0 ≤ P) (hper : ∀ x, f (x+P) = f x) (h : lowerCurvature f p)
    (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 P) :
    f (a+t) - f a ≤ p/4*t*(P-t) := by
  let u (x : ℝ) := f (a+x) - f a - p/4*x*(P-x)
  have hu : Continuous u := by unfold u; fun_prop
  have hz : u 0 = 0 := by simp [u]
  have he : u P = 0 := by simp [u,hper]
  have hm (x y : ℝ) : 2 * u x ≤ u (x+y) + u (x-y) := by
    have hi := h (a+x) y
    rw [add_assoc,add_sub_assoc] at hi
    unfold u
    linarith
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hp⟩ hu.continuousOn
  suffices u x ≤ 0 from sub_nonpos.mp ((hmax ht).trans this)
  rcases le_total (x+x) P with h'|h'
  · have h₁ := hm x x
    rw [sub_self,hz] at h₁
    have h₂ : u (x+x) ≤ u x := hmax ⟨add_nonneg hx.1 hx.1,h'⟩
    linarith
  · have h₁ := hm x (P-x)
    rw [show x+(P-x)=P by ring,he] at h₁
    have h₂ : u (x-(P-x)) ≤ u x := hmax ⟨by linarith,by linarith [hx.2]⟩
    linarith

theorem short_step {f : ℝ → ℝ} {p : ℝ} (hf : Continuous f) (hp : 0 ≤ p)
    (hper : ∀ x, f (x+4*Real.pi) = f x) (h : lowerCurvature f p)
    (a : ℝ) {t : ℝ} (ht : |t| ≤ 4*Real.pi) :
    f (a+t) - f a ≤ 4*|t| * p := by
  have hP : 0 ≤ 4*Real.pi := by positivity
  have hk := Real.pi_lt_four
  rcases le_total 0 t with h'|h'
  · rw [abs_of_nonneg h'] at ht ⊢
    refine (parabola hf hP hper h a (t := t) ⟨h',ht⟩).trans ?_
    linarith [mul_le_mul_of_nonneg_left (show 4*Real.pi-t ≤ 16 by linarith) (mul_nonneg hp h')]
  · rw [abs_of_nonpos h'] at ht ⊢
    have hx := parabola hf hP hper h a (t := t+4*Real.pi) ⟨by linarith,by linarith⟩
    rw [← add_assoc,hper] at hx
    refine hx.trans ?_
    linarith [mul_le_mul_of_nonneg_left (show t+4*Real.pi ≤ 16 by linarith)
      (mul_nonneg hp (neg_nonneg.mpr h'))]

theorem variation {f : ℝ → ℝ} {p : ℝ} (hf : Continuous f) (hp : 0 ≤ p)
    (hper : ∀ x, f (x+4*Real.pi) = f x) (h : lowerCurvature f p)
    (a : ℝ) {t : ℝ} (ht : |t| ≤ 4*Real.pi) :
    |f (a+t) - f a| ≤ 4*|t| * p := by
  refine abs_sub_le_iff.mpr ⟨short_step hf hp hper h a ht,?_⟩
  simpa using short_step hf hp hper h (a+t) (t := -t) (by rw [abs_neg]; exact ht)

end Flux
end Plaquette
