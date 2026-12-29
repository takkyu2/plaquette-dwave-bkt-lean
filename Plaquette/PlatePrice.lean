module

public import Plaquette.LongClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Quantitative bounds on four arbitrary layers at the twist scale. -/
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
variable (a : Fin 3)


variable {g β u : ℝ} {N : ℕ}

theorem fees {L : ℝ} (h : Train g β N) (hs : Precision g β L u) :
    chi 64 N g / L ≤ 0.102*u^2 ∧ chi 64 N g / L^2 ≤ 0.000011*u^2 ∧
    (440000/(N:ℝ))/L^2 ≤ 0.000001*u^2 := by
  have hp : 0 < L := by linarith only [hs.len]
  refine ⟨hs.scaled ?_,hs.scaled ?_,hs.scaled ?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h.fee hp.le]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.fee hp.le,
      mul_le_mul_of_nonneg_right hs.len hp.le,hp]
  · rw [div_mul_eq_mul_div (_/_),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.extra hp.le,
      mul_le_mul_of_nonneg_right hs.len hp.le,hp]

structure Plates (Q : Profile n d → ℝ) (a : Fin n) (u : ℝ) : Prop where
  near : ∀ i j, 0.0288 ≤ cov Q (plane a i) (plane a j)
  flat : ∀ i j k l, cov Q (plane a i) (plane a j) ≤ cov Q (plane a k) (plane a l) + 0.00001
  gap : ∀ i j k l, cov Q (plane a i - plane a j) (plane a k - plane a l) ≤ 0.02551*u^2

variable (hd : 0 < d) (hn : 64 + 2*3 ≤ 70)

theorem actual_plates (hl : 2 ≤ d) (he : Even d) (hg : 0 < g)
    (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2) (hu : β*g^2 ≤ 0.001*volume 3 d)
    (h : Train g β N) (hs : Precision g β (length d) u) :
    Plates (responseQ hd hn g β N) a u := by
  let Q := responseQ hd hn g β N
  have hr := actual_reflect hd hn he hg h.le h.pos
  have hi' := infrared hd hn he hg h.le (by norm_num) h.pos
  have hp := point_price hd hn hg.le h.le h.pos
  obtain ⟨h₁,_,h₃⟩ := fees h hs
  have h₂ := pow_le_pow_left₀ hs.pos.le hs.cap 2
  have hχ := (chi_pos (by norm_num : 0 < 64) h.pos hg).le
  have ha (i j : Cycle d) : -0.000001*u^2 ≤ Q (plane a i - plane a j) := by
    have hs' := plane_lower a hr hp i j
    rw [neg_div] at hs'
    linarith only [h₃,hs']
  have ht (i j : Cycle d) : Q (plane a i - plane a j) ≤ 0.0255*u^2 := by
    refine (plane_upper a hχ hi' i j).trans ?_
    rw [show chi 64 N g / (4 * length d) = chi 64 N g / length d / 4 by ring]
    linarith only [h₁]
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hm := global_time hd hn hl he hg hi hb hc hu h.many h.fit h.high
    have hv := plane_relative a hr hp i
    rw [show (440000/(N:ℝ))/(2*length d^2) = (440000/(N:ℝ))/length d^2/2 by ring] at hv
    rw [plane_cov a hr i j i]
    unfold Q at ht
    linarith only [h₂,h₃,hm,hv,ht i j]
  · intro i j k l
    rw [plane_cov a hr i j i,plane_cov a hr k l i]
    unfold Q at ht ha
    linarith only [ha i j,ht k l,h₂]
  · intro i j k l
    refine (gap_cov a hr hp hχ hi' i j k l).trans ?_
    rw [show chi 64 N g / (4 * length d) = chi 64 N g / length d / 4 by ring]
    linarith only [h₁,h₃,sq_nonneg u]

end Layer


end Crystal
end Plaquette
