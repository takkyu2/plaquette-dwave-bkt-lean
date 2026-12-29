module

public import Plaquette.RunScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The numerical choices in (B35)–(B36). Explicit tolerances suffice without taking a limit in a model parameter. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale

variable {l u T U D C : ℝ} {t w : ℕ → ℝ → ℝ}

def mainWidth (K δ : ℝ) := δ / (10*K)

def slack (K δ D : ℝ) := mainWidth K δ / (100*D)

variable {K δ : ℝ}

theorem scales (hK : 0 < K) (hD : 1 ≤ D) (hC : 0 < C)
    (hd : 0 < δ) (he : δ ≤ K / (160*C*D)) :
    let T := mainWidth K δ
    let U := slack K δ D
    0 < T ∧ 0 < U ∧ D*U ≤ T/2 ∧ C*(U+T)^2 ≤ U/4 := by
  intro T U
  have ht : 0 < T := by unfold T mainWidth; positivity
  have hu : 0 < U := by unfold U slack; positivity
  have he₁ : D*U = T/100 := by unfold U slack T; field_simp
  have he₂ : U ≤ T := by nlinarith
  refine ⟨ht,hu,by linarith,?_⟩
  have hi : 1600*C*D*T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at he
    unfold T mainWidth
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : U+T ≤ 2*T) 2) hC.le).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < D by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hi ht.le]

theorem start_signs (hk : 0 < K) (hd : 0 < δ) (hu : δ ≤ K/2)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (K-δ) (K+δ), |f x - (K-x)/(2*x)| ≤ mainWidth K δ) :
    mainWidth K δ ≤ f (K-δ) ∧ f (K+δ) ≤ -mainWidth K δ := by
  have hp : 0 < K-δ := by linarith
  have ha : K-δ ≤ K+δ := by linarith
  have hb (x : ℝ) (hx : x ∈ Icc (K-δ) (K+δ)) : 2 * mainWidth K δ ≤ δ / (2*x) := by
    have h₀ := hp.trans_le hx.1
    unfold mainWidth
    field_simp
    linarith [hx.2]
  have ha₁ := (abs_le.mp (hf _ (left_mem_Icc.mpr ha))).1
  have ha₂ := (abs_le.mp (hf _ (right_mem_Icc.mpr ha))).2
  rw [sub_sub_cancel] at ha₁
  rw [show K-(K+δ) = -δ by ring,neg_div] at ha₂
  exact ⟨by linarith [hb _ (left_mem_Icc.mpr ha)],by linarith [hb _ (right_mem_Icc.mpr ha)]⟩

theorem shoot (hK : 0 < K) (hD : 1 ≤ D) (hC : 0 < C)
    (hd : 0 < δ) (he : δ ≤ K / (160*C*D)) (hu : δ ≤ K/2)
    (hc : ∀ i, ContinuousOn (t i) (band (K-δ) (K+δ) (mainWidth K δ) t i))
    (hf : ∀ x ∈ Icc (K-δ) (K+δ), |t 0 x - (K-x)/(2*x)| ≤ mainWidth K δ)
    (hi : ∀ x ∈ Icc (K-δ) (K+δ), 0 ≤ w 0 x ∧ w 0 x ≤ slack K δ D)
    (hw : ∀ i, ∀ x ∈ band (K-δ) (K+δ) (mainWidth K δ) t (i+1),
      BoundStep (mainWidth K δ) (slack K δ D) C w t x i)
    (ht : ∀ i, ∀ x ∈ band (K-δ) (K+δ) (mainWidth K δ) t (i+1),
      0 ≤ w i x ∧ w i x ≤ width (slack K δ D) i → |t (i+1) x - t i x| ≤ D*w i x) :
    ∃ x ∈ Icc (K-δ) (K+δ), ∀ i, |t i x| ≤ width (mainWidth K δ) i ∧
      0 ≤ w i x ∧ w i x ≤ width (slack K δ D) i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scales hK hD hC hd he
  obtain ⟨hl,hr⟩ := start_signs hK hd hu hf
  exact two_scales (by linarith) h₁ h₂.le hC.le (by linarith) h₃ h₄ hc hl hr hi hw ht

end Scale
end Plaquette
