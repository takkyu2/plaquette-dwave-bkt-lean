module

public import Plaquette.SquareDense
public import Plaquette.SquareStatic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Fitting a single long row when the reduced inverse temperature is logarithmic. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Flow (length length_pos)
open Crystal.Layer

theorem log_large (hl : 10^25 ≤ d) : 50 ≤ Sheet.effort (d+1) := by
  have he : 10^25 ≤ (d:ℝ) := by exact_mod_cast hl
  have ht : 49 ≤ Real.log (((d+1:ℕ):ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (49:ℝ) = (↑(49:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    push_cast
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3) 49).trans (by linarith only [he])
  unfold Sheet.effort
  linarith only [ht]

theorem square_window (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hc : 50 ≤ β*g^2) :
    ∃ m : ℕ, 10^20 ≤ m ∧ 80*m+4176 ≤ β ∧ β ≤ 160*m ∧ 1/2 ≤ m*g^2 := by
  have hb : 10^30 ≤ β := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
    norm_num at hi
    linarith only [hc,pow_le_pow_left₀ hg.le hi 2]
  let m := ⌊β/90⌋₊
  have hl : β/90 < m+1 := Nat.lt_floor_add_one _
  have hh : (m:ℝ) ≤ β/90 := Nat.floor_le (by linarith only [hb])
  have hm : (10:ℝ)^20 ≤ m := by linarith only [hl,hb]
  have hx : β ≤ 100*m := by linarith only [hl,hb]
  exact ⟨m,by exact_mod_cast hm,by linarith only [hh,hb],by linarith only [hx,hb],
    by linarith only [hc,mul_le_mul_of_nonneg_right hx (sq_nonneg g)]⟩

end SquareBlock
end Surface
end Plaquette
