module

public import Plaquette.GlobalTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Choose a clock train whose length is proportional to the inverse temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable {N : ℕ} {g β : ℝ}

structure Train (g β : ℝ) (N : ℕ) : Prop where
  many : 10^20 ≤ N
  fit : 80*N + 4176 ≤ β
  high : 80*N ≤ β/280
  low : 0.00355*β ≤ 80*N
  fee : chi 64 N g * (β*g^2) ≤ 0.102
  extra : 440000/(N:ℝ) * (β*g^2) ≤ 0.000001

theorem Train.pos (h : Train g β N) : 0 < N :=
  lt_of_lt_of_le (by norm_num) h.many

theorem Train.le (h : Train g β N) : 80*N ≤ β := by linarith only [h.fit]

theorem long_clock (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : 1/200 ≤ β*g^2) : ∃ N, Train g β N := by
  have hb : 10^30 ≤ β := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
    norm_num at hi
    linarith only [hc,pow_le_pow_left₀ hg.le hi 2]
  let N := ⌊β/22400⌋₊
  have hl : β/22400 < N+1 := Nat.lt_floor_add_one _
  have hh : (N:ℝ) ≤ β/22400 := Nat.floor_le (by linarith only [hb])
  have hm : (10:ℝ)^20 ≤ N := by linarith only [hl,hb]
  have hs : 0.00355*β ≤ 80*N := by linarith only [hl,hb]
  have hp : 0 < (N:ℝ) := by linarith only [hm]
  refine ⟨N,by exact_mod_cast hm,by linarith only [hh,hb],by linarith only [hh],hs,?_,?_⟩
  · have hf := strength_pos
    rw [chi,Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) strength_floor 2)
      (mul_le_mul_of_nonneg_right hs (sq_nonneg g))
      (by linarith only [hc] : 0 ≤ 0.00355 * β * g^2) (sq_nonneg _),hc]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    norm_num at hi
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hi 2)
      (show 0 ≤ β by linarith only [hb]),hs,hb]

variable {L u : ℝ}

structure Precision (g β L u : ℝ) : Prop where
  pos : 0 < u
  cap : u ≤ 0.001
  balance : β*g^2*L*u^2 = 1
  len : 10000 ≤ L

theorem precision (hc : 1/200 ≤ β*g^2) (hl : 200000000 ≤ L) :
    ∃ u, Precision g β L u := by
  have hp : 10^6 ≤ β*g^2*L := by
    linarith only [mul_le_mul hc hl (by norm_num) (by linarith only [hc] : 0 ≤ β*g^2)]
  have ht : 0 < β*g^2*L := by linarith only [hp]
  have hz := Real.sqrt_pos.2 ht
  refine ⟨(Real.sqrt (β*g^2*L))⁻¹,by positivity,?_,?_,by linarith only [hl]⟩
  · rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1000) ht.le).mpr (by linarith only [hp])]
  · rw [inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']

theorem Precision.scaled (h : Precision g β L u) {r c : ℝ} (hc : r * (β*g^2*L) ≤ c) :
    r ≤ c * u^2 := by
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
  rwa [mul_assoc,h.balance,mul_one] at ht

end Layer


end Crystal
end Plaquette
