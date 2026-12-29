module

public import Plaquette.Ceiling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bounds on the overlaps of the trial vector, without
floating-point estimates on eigenvectors or square roots. -/

@[expose] public section
noncomputable section
namespace Plaquette
namespace Local

theorem scalar_interval (A C K N : ℝ) {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hlt : l < r) (hk : A^2 ≤ K)
    (h1 : K*l^2+N ≤ (A*l+C)^2) (h2 : K*r^2+N ≤ (A*r+C)^2) :
    K*x^2+N ≤ (A*x+C)^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  have e1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr)
  have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hl)
  have e3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl))
    (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hlt.le))
  linarith only [e1,e2,e3]

theorem two_interval (A B C K L N : ℝ) {l r x m n y : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hm : m ≤ y) (hn : y ≤ n)
    (hlt : l < r) (hmt : m < n) (hk : A^2 ≤ K) (hj : B^2 ≤ L)
    (h1 : K*l^2+L*m^2+N ≤ (A*l+B*m+C)^2)
    (h2 : K*l^2+L*n^2+N ≤ (A*l+B*n+C)^2)
    (h3 : K*r^2+L*m^2+N ≤ (A*r+B*m+C)^2)
    (h4 : K*r^2+L*n^2+N ≤ (A*r+B*n+C)^2) :
    K*x^2+L*y^2+N ≤ (A*x+B*y+C)^2 := by
  rw [add_assoc,add_assoc (A*x)]
  apply scalar_interval A _ K _ hl hr hlt hk
  · linarith only [scalar_interval B (A*l+C) L (K*l^2+N) hm hn hmt hj
      (by linarith only [h1]) (by linarith only [h2])]
  · linarith only [scalar_interval B (A*r+C) L (K*r^2+N) hm hn hmt hj
      (by linarith only [h3]) (by linarith only [h4])]

theorem lower_sqrt {a b u v : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (_hv : 0 ≤ v) (hs : a*v^2*b ≤ u^2) :
    v * Real.sqrt b ≤ (Real.sqrt a)⁻¹ * u := by
  rw [← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  have he : (v * Real.sqrt b * Real.sqrt a)^2 ≤ u^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb]
    linarith
  nlinarith [show 0 ≤ v*Real.sqrt b*Real.sqrt a by positivity]

variable {l : Levels} {U d : ℝ}

theorem Matches.amplitude_bounds (h : Matches l U d) :
    11/20 ≤ l.a ∧ l.a ≤ 1 ∧ 17/20 ≤ l.c ∧ l.c ≤ 13/10 := by
  obtain ⟨ht,hT,_⟩ := h.pitch
  unfold pitchS at ht hT
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [h.tighterS,h.diffS.1]

theorem Matches.aS0 (h : Matches l U d) :
    27/20 * Real.sqrt (mass trial0) ≤ aS l (coords trial0) := by
  obtain ⟨hl,hr,hm,hn⟩ := h.amplitude_bounds
  have e : aS l (coords trial0) = (Real.sqrt (4*sLen l))⁻¹ *
      (580*l.a + 712*l.c + 1448) := by
    unfold aS
    congr 1
    norm_num [coords,gE,trial0]
    ring
  rw [e,mass0]
  apply lower_sqrt (mul_pos (by norm_num) (sLen_pos l)) (by norm_num) (by linarith) (by norm_num)
  have z := two_interval 580 712 1448
    (4*(27/20)^2*243404) (4*(27/20)^2*243404) (2*(4*(27/20)^2*243404)) hl hr hm hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold sLen ns
  linarith

theorem Matches.aS1 (h : Matches l U d) :
    27/20 * Real.sqrt (mass trial1) ≤ aS l (coords trial1) := by
  obtain ⟨hl,hr,hm,hn⟩ := h.amplitude_bounds
  have e : aS l (coords trial1) = (Real.sqrt (4*sLen l))⁻¹ *
      (520*l.a + 676*l.c + 1412) := by
    unfold aS
    congr 1
    norm_num [coords,gE,trial1]
    ring
  rw [e,mass1]
  apply lower_sqrt (mul_pos (by norm_num) (sLen_pos l)) (by norm_num) (by linarith) (by norm_num)
  have z := two_interval 520 676 1412
    (4*(27/20)^2*226280) (4*(27/20)^2*226280) (2*(4*(27/20)^2*226280)) hl hr hm hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold sLen ns
  linarith

theorem Matches.aB0 (h : Matches l U d) :
    47/50 * Real.sqrt (mass trial0) ≤ aB l (coords trial0) := by
  obtain ⟨hl,hr,hm,hn⟩ := h.pBounds
  have e : aB l (coords trial0) = (Real.sqrt (4*bLen l))⁻¹ *
      (1200*l.p + 248*l.r + 1292) := by
    unfold aB
    congr 1
    norm_num [coords,gE,trial0]
    ring
  rw [e,mass0]
  apply lower_sqrt (mul_pos (by norm_num) (bLen_pos l)) (by norm_num) (by linarith) (by norm_num)
  have z := two_interval 1200 248 1292
    (3*(4*(47/50)^2*243404)) (4*(47/50)^2*243404) (4*(4*(47/50)^2*243404)) hl hr hm hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bLen nb
  linarith

theorem Matches.aB1 (h : Matches l U d) :
    47/50 * Real.sqrt (mass trial1) ≤ aB l (coords trial1) := by
  obtain ⟨hl,hr,hm,hn⟩ := h.pBounds
  have e : aB l (coords trial1) = (Real.sqrt (4*bLen l))⁻¹ *
      (1200*l.p + 212*l.r + 1196) := by
    unfold aB
    congr 1
    norm_num [coords,gE,trial1]
    ring
  rw [e,mass1]
  apply lower_sqrt (mul_pos (by norm_num) (bLen_pos l)) (by norm_num) (by linarith) (by norm_num)
  have z := two_interval 1200 212 1196
    (3*(4*(47/50)^2*226280)) (4*(47/50)^2*226280) (4*(4*(47/50)^2*226280)) hl hr hm hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bLen nb
  linarith

end Local
end Plaquette
