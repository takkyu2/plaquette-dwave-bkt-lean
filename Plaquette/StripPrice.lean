module

public import Plaquette.StripBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Planar line averages in the regime of a macroscopic uniform mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos length_card)
variable (a : Fin 2)


variable {g β u : ℝ} {N : ℕ}

theorem thin_scale (hc : 10^6 ≤ β*g^2) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.001 ∧ β*g^2*u^2 = 1 := by
  have ht : 0 < β*g^2 := by linarith only [hc]
  have hz := Real.sqrt_pos.2 ht
  refine ⟨(Real.sqrt (β*g^2))⁻¹,by positivity,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1000) ht.le).mpr (by linarith only [hc])]
  · rw [inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']

theorem thin_scaled (h : β*g^2*u^2 = 1) {r c : ℝ} (hc : r*(β*g^2) ≤ c) :
    r ≤ c*u^2 := by
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
  rwa [mul_assoc,h,mul_one] at ht

variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

theorem strip_prices (he : Even d) (hg : 0 < g)
    (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : Sheet.effort (d+1) ≤ β*g^2)
    (hu : β*g^2 ≤ volume 2 d) (h : Train g β N)
    (hp : 0 < u) (hb' : u ≤ 0.001) (hs : β*g^2*u^2 = 1) :
    Plates (responseQ hd hn g β N) a u := by
  let Q := responseQ hd hn g β N
  have hr := actual_reflect hd hn he hg h.le h.pos
  have hi' := infrared hd hn he hg h.le (by norm_num) h.pos
  have h₁ := thin_scaled hs h.fee
  have h₂ := pow_le_pow_left₀ hp.le hb' 2
  have h₃ := thin_scaled hs h.extra
  have hχ := (chi_pos (by norm_num : 0 < 64) h.pos hg).le
  have ha (i j : Cycle d) : -(0.000001*u^2) ≤ Q (plane a i - plane a j) :=
    (neg_le_neg h₃).trans (strip_lower a hd hn hg.le h.le h.pos i j)
  have ht (i j : Cycle d) : Q (plane a i - plane a j) ≤ 0.0255*u^2 :=
    (strip_upper a hχ hi' i j).trans (by linarith only [h₁])
  unfold Q at ht ha
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hm := Sheet.plateau hd hn he hg hi hb hc hu h
    have hv := strip_relative a hr ha i
    rw [plane_cov a hr i j i]
    linarith only [h₂,hm,hv,ht i j]
  · intro i j k l
    rw [plane_cov a hr i j i,plane_cov a hr k l i]
    linarith only [ha i j,ht k l,h₂]
  · intro i j k l
    rw [cov_diff a hr,plane_cov a hr i k i,plane_cov a hr j l i,
      plane_cov a hr i l i,plane_cov a hr j k i]
    linarith only [ha i k,ha j l,ht i l,ht j k,sq_nonneg u]
end Layer


end Crystal
end Plaquette
