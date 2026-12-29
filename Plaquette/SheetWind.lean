module

public import Plaquette.PriceBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! An exchange-scale infrared bound with a thermal part and a mixed quadratic inequality. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

open Time.Band
namespace Sheet


theorem fits_exists (h : 20000 ≤ β) : ∃ N, Fits β N := by
  have hu := Nat.floor_le (show 0 ≤ β/80 by linarith only [h])
  have hl := Nat.lt_floor_add_one (β/80)
  have hn : 201 ≤ ⌊β/80⌋₊ := by
    exact_mod_cast (show (201:ℝ) ≤ ⌊β/80⌋₊ by linarith only [hl,h])
  refine ⟨⌊β/80⌋₊-1,by omega,?_,?_⟩ <;> rw [Nat.cast_sub (by omega),Nat.cast_one] <;>
    linarith only [hu,hl]

variable {w v : Grid n d → ℝ} {e s : ℝ}

theorem quantum_inequality (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 20000 ≤ β) (hw : Admits w e) (hc : cost hd hn g β v ≤ g^2*s) (r : ℝ) :
    4*r * cross hd hn g β w v ≤ r^2*s + 0.000358*e := by
  obtain ⟨N,hr⟩ := fits_exists hb
  obtain ⟨u,hu⟩ := low_row hd hn he hg hi hr hw
  have hk := row_ineq ((network hd hn).ham_sym g) hr (probes_tr hd hn g v)
    (packet_tr hd hn g w) u (r/g^2)
  rw [cost_network] at hk
  unfold cross
  unfold spread at hu
  field_simp at hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  linarith only [hk,mul_le_mul_of_nonneg_left hu (sq_nonneg g),
    mul_le_mul_of_nonneg_left hc (sq_nonneg r)]

def thermal (g β : ℝ) (w : Grid n d → ℝ) :=
  Time.pair ((network hd hn).ham g) β (β/2) (packet hd hn g w) (packet hd hn g w)

theorem thermal_inequality (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 20000 ≤ β) (hw : Admits w e) :
    β*g^2 * thermal hd hn g β w ≤ 0.000362*e := by
  obtain ⟨N,hr⟩ := fits_exists hb
  obtain ⟨u,hu⟩ := low_row hd hn he hg hi hr hw
  have hk := center_ineq ((network hd hn).ham_sym g) (packet_tr hd hn g w) β u
  have hp := time_lower ((network hd hn).ham_sym g) (packet_tr hd hn g w) β (β/2)
  have hl : β ≤ 1.01*(80*N) := by
    linarith only [hr.right,show 200 ≤ (N:ℝ) by exact_mod_cast hr.many]
  unfold thermal
  unfold spread at hu
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg g) hp),
    mul_le_mul_of_nonneg_left hk (sq_nonneg g),hu,hw.nonneg]

end Sheet

end Crystal
end Plaquette
