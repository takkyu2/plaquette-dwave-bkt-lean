module

public import Plaquette.LightRates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A stricter price for the three-dimensional quantum term using only the heat sum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal.Light.Aurora
open Filter Topology Real
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d N : ℕ} {b g β α : ℝ}

theorem tangent {x : ℝ} (h : |x| ≤ 1) :
    weight x ≤ (3/4)*window x + (1/3)*(heat x - 1/2) := by
  by_cases hx : x = 1
  · norm_num [hx,weight,window,scale,heat]
  have hp := (abs_le.mp h).2.lt_of_ne hx
  have hs : 0 < scale x := sqrt_pos.mpr (by linarith only [hp])
  have hw : 0 ≤ window x := by unfold window;linarith only [(abs_le.mp h).1]
  have he : heat x - 1/2 = window x / scale x ^ 2 := by
    rw [scale_sq h,heat,window]
    have ht : 0 < 1-x := by linarith only [hp]
    field_simp
    ring
  rw [weight,he]
  field_simp
  linarith only [mul_nonneg hw (sq_nonneg (3*scale x - 2))]

theorem cube (hd : 2 ≤ d) : diag 3 d ≤ 0.8 := by
  have he := sum_le_sum (s:=univ) fun (k : Grid 3 d) _ => tangent (speed_bound k)
  have hz := speed_neg (n:=3) (d:=d) id
  simp only [id_eq,sum_neg_distrib] at hz
  have hz' : ∑ k : Grid 3 d, speed k = 0 := by linarith only [hz]
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    window,← sum_div,hz',mul_one] at he
  rw [diag,div_le_iff₀ (vol_pos _ _)]
  unfold vol
  have hh := cube_heat hd
  have hp := vol_pos 3 d
  unfold vol at hh hp
  linarith only [he,hh,hp]

def diagonal (n : ℕ) : ℝ := if n = 2 then 0.831 else 0.8

theorem diagonal_bound (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    diag n d ≤ diagonal n := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact diag_bound hn hu hd
  exact cube (by omega)

end Crystal.Light.Aurora
end Plaquette
