module

public import Plaquette.OnePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Choose the number of shots as a function of the coupling alone. -/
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


def shots (g : ℝ) : ℕ := ⌊0.004995/(80*g^2)⌋₊

theorem shots_range (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    0.00499 ≤ 80 * (shots g:ℝ) * g^2 ∧ 80 * (shots g:ℝ) * g^2 ≤ 0.004995 := by
  have hp : 0 < 80*g^2 := by positivity
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le
    (by positivity : 0 ≤ (0.004995:ℝ)/(80*g^2)))
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (0.004995/(80*g^2)))
  norm_num at hi
  unfold shots
  constructor <;> linarith only [hu,hl,pow_le_pow_left₀ hg.le hi 2]

theorem shots_many (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) : 10^20 ≤ shots g := by
  have hl := (shots_range hg hi).1
  suffices h : (10:ℝ)^20 ≤ (shots g:ℝ) by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  norm_num at hi
  linarith only [hl,pow_le_pow_left₀ hg.le hi 2]

theorem shots_pos (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) : 0 < shots g :=
  lt_of_lt_of_le (by norm_num) (shots_many hg hi)

theorem shots_short (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : 1/200 ≤ β*g^2) : 80*(shots g:ℝ)+4176 ≤ β := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  have hu := (shots_range hg hi).2
  norm_num at hi
  linarith only [hc,hu,pow_le_pow_left₀ hg.le hi 2]

theorem shots_fit (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : 1/200 ≤ β*g^2) : 80*(shots g:ℝ) ≤ β := by
  linarith only [shots_short hg hi hc]

theorem small_chi (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    chi 64 (shots g) g ≤ 0.072 := by
  have hn' := shots_pos hg hi
  have hs := strength_pos
  rw [chi,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) strength_floor 2)
    (shots_range hg hi).1 (by norm_num) (sq_nonneg _)]

theorem difference_price {h3 : 0 < d} (hd' : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hc : 1/200 ≤ β*g^2)
    (x y : Grid 3 d) :
    responseQ h3 (by decide : 64 + 2*3 ≤ 70) g β (shots g) (atomAt x - atomAt y) ≤ 0.0432 := by
  obtain ⟨f,hl,hv⟩ := Flow.resistance hd' x y
  rw [← hl]
  exact (infrared h3 (by decide) he hg (shots_fit hg hi hc) (by norm_num)
    (shots_pos hg hi) f).trans
    ((mul_le_mul (small_chi hg hi) hv (dir_nonneg _) (by norm_num)).trans (by norm_num))

end Crystal
end Plaquette
