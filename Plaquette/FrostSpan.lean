module

public import Plaquette.FrostMono
public import Plaquette.SquareCold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Geometric bounds at the lower edge of the molecular temperature window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Crystal.Light.Aurora
theorem log_wide (hl : 10^25 ≤ d) : 16 ≤ Sheet.effort (d+1) := by
  have he : 10^25 ≤ (d:ℝ) := by exact_mod_cast hl
  have ht : 15 ≤ Real.log (((d+1:ℕ):ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (15:ℝ) = (↑(15:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    push_cast
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3) 15).trans (by linarith only [he])
  unfold Sheet.effort
  linarith only [ht]

theorem enough (hn : 2 ≤ n) (hu : n ≤ 3) (hl : 10^25 ≤ d)
    (hc : start n d ≤ β*g^2) (w : Window K m δ β) :
    1000 ≤ K*Optic.unit m δ*g^2*Flow.length d^(n-2) := by
  have ht := (mul_le_mul_of_nonneg_right w.total (sq_nonneg g))
  have hx : start n d ≤ 160*(K*Optic.unit m δ*g^2) := by linarith only [hc,ht]
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · norm_num [Light.Aurora.start] at hx ⊢
    linarith only [hx,log_wide hl]
  · norm_num [Light.Aurora.start] at hx ⊢
    exact (show (1000:ℝ) ≤ (100/160)*10^25 by norm_num).trans
      (mul_le_mul (by linarith only [hx]) (SquareBlock.length_large hl)
        (by norm_num) (by linarith only [hx]))

theorem small_time (hn : 2 ≤ n) (hl : 10^25 ≤ d) (hv : β*g^2 < 10^28) :
    β*g^2 ≤ Light.vol n d / 10^20 := by
  change _ ≤ volume n d / _
  rw [Layer.volume_count]
  have hp := SquareBlock.length_large hl
  have ht := (pow_le_pow_left₀ (by norm_num) hp 2).trans
    (pow_le_pow_right₀ (by linarith only [hp]) hn)
  linarith only [ht,hv]

end Mol.Dimer.Fold.Frost
end Plaquette
