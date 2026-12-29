module

public import Plaquette.SelectScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scalar estimates in (B32) imply (B36), including the quadratic error in the marginal coupling. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale

variable {l u T U D C : ℝ} {t w : ℕ → ℝ → ℝ}

theorem stays_small {x y : ℝ} {i : ℕ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (h₂ : C*(U+T)^2 ≤ U/4)
    (hx : 0 ≤ x) (hu : x ≤ width U i) (ht : |y| ≤ width T i) :
    x/4 + C*(x+|y|)^2 ≤ width U (i+1) := by
  let a := (1/2:ℝ)^i
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw : x + |y| ≤ (U+T)*a := by rw [add_mul]; exact add_le_add hu ht
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hC
  rw [mul_pow,← mul_assoc] at hs
  have hh := hs.trans (mul_le_mul h₂ (by nlinarith : a^2 ≤ a) (sq_nonneg _) (by positivity))
  rw [width_succ]
  change x ≤ U*a at hu
  change _ ≤ U*a/2
  linarith

def BoundStep (T U C : ℝ) (w t : ℕ → ℝ → ℝ) (x : ℝ) (i : ℕ) :=
  0 ≤ w i x ∧ w i x ≤ width U i → |t i x| ≤ width T i →
    0 ≤ w (i+1) x ∧ w (i+1) x ≤ w i x/4 + C * (w i x + |t i x|)^2

theorem iterates (hC : 0 ≤ C) (hU : 0 ≤ U) (h₂ : C*(U+T)^2 ≤ U/4)
    {x : ℝ} (hi : 0 ≤ w 0 x ∧ w 0 x ≤ U)
    (hw : ∀ i, x ∈ band l u T t (i+1) → BoundStep T U C w t x i)
    (i : ℕ) (hx : x ∈ band l u T t i) :
    0 ≤ w i x ∧ w i x ≤ width U i := by
  induction i with
  | zero => simpa [width] using hi
  | succ i ih =>
    have hh := ih ((band_step i).le hx).1
    have ht := hx.2 i (by omega)
    have hn := hw i hx hh ht
    exact ⟨hn.1,hn.2.trans (stays_small hC hU h₂ hh.1 hh.2 ht)⟩

theorem two_scales (h : l ≤ u) (hT : 0 < T) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (h₁ : D*U ≤ T/2) (h₂ : C*(U+T)^2 ≤ U/4)
    (hc : ∀ i, ContinuousOn (t i) (band l u T t i))
    (hl : T ≤ t 0 l) (hu : t 0 u ≤ -T)
    (hi : ∀ x ∈ Icc l u, 0 ≤ w 0 x ∧ w 0 x ≤ U)
    (hw : ∀ i, ∀ x ∈ band l u T t (i+1), BoundStep T U C w t x i)
    (hd : ∀ i, ∀ x ∈ band l u T t (i+1), 0 ≤ w i x ∧ w i x ≤ width U i →
      |t (i+1) x - t i x| ≤ D*w i x) :
    ∃ x ∈ Icc l u, ∀ i, |t i x| ≤ width T i ∧ 0 ≤ w i x ∧ w i x ≤ width U i := by
  have hb (i : ℕ) (x : ℝ) (hx : x ∈ band l u T t i) :=
    iterates hC hU h₂ (hi x hx.1) (fun j h' => hw j x h') i hx
  have hs (i : ℕ) (x : ℝ) (hx : x ∈ band l u T t (i+1)) :
      |t (i+1) x - t i x| ≤ width T i / 2 := by
    have hh := hb i x ((band_step i).le hx).1
    refine ((hd i x hx hh).trans (mul_le_mul_of_nonneg_left hh.2 hD)).trans ?_
    rw [width,width,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring)
  obtain ⟨x,hx,ht⟩ := tune h hT hc hl hu hs
  exact ⟨x,hx,fun i => ⟨ht i,hb i x ⟨hx,fun j _ => ht j⟩⟩⟩

end Scale
end Plaquette
