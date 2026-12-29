module

public import Plaquette.BarReady
public import Plaquette.ReedGrow
public import Plaquette.DawnTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The closed-sector error still vanishes when amplified by a torus resistance. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Coarse Coarse.Choices Plaquette.Test
variable {d m : ℕ}

def ell (n : ℕ) := Real.log (side n)
theorem ell_nn (n : ℕ) : 0 ≤ ell n :=
  Real.log_nonneg (by unfold side;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem ell_le (n : ℕ) : ell n ≤ side n :=
  (Real.log_le_sub_one_of_pos (Flux.side_pos _)).trans (by linarith)

theorem length_formula (d m : ℕ) : lengthR (levels d m) = lengthR d ^ (m+1) := by
  induction m with
  | zero => simp [levels]
  | succ m ih => rw [length_next,ih,← pow_succ']

theorem log_boundary (d m : ℕ) :
    Real.log (Horizon.boundary d (m+1)) ≤ (40000+lengthR d)*((m:ℝ)+2)^2 := by
  have hp := lengthR_pos d
  have hr := rim_one (m+1)
  rw [Horizon.boundary,length_formula,Real.log_mul (by linarith : Horizon.rim (m+1) ≠ 0) (by positivity),
    Real.log_pow]
  have hi := Real.log_le_sub_one_of_pos (show 0 < Horizon.rim (m+1) by linarith)
  have h := Real.log_le_sub_one_of_pos hp
  have hx : ((m:ℝ)+2) ≤ ((m:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [Horizon.rim,Horizon.radius] at hi ⊢
  push_cast at hi ⊢
  linarith only [hi,mul_le_mul_of_nonneg_left (h.trans (sub_le_self _ zero_le_one))
    (show 0 ≤ (m:ℝ)+2 by positivity),mul_le_mul_of_nonneg_right hx hp.le]

def budget (d m : ℕ) :=
  (40000+lengthR d)*((m:ℝ)+2)^2 * Horizon.error d 1 1 m

theorem budget_zero (d : ℕ) : Tendsto (budget d) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 6 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp (tendsto_add_atTop_nat 2)
  have ht := h.const_mul ((40000+lengthR d) * (40000 * lengthR d)^2 * 8)
  rw [mul_zero] at ht
  refine ht.congr fun m => ?_
  simp only [Function.comp_apply]
  rw [budget,Horizon.error,Horizon.rim,Horizon.radius,Scale.width,pow_add]
  push_cast
  ring

def tail (hd : 4003 ≤ lengthR d) (n : ℕ) := Horizon.error d 1 1 (depth hd n)

theorem tail_nn (hd : 4003 ≤ lengthR d) (n : ℕ) : 0 ≤ tail hd n := by
  unfold tail Horizon.error Scale.width
  positivity

theorem log_tail (hd : 4003 ≤ lengthR d) :
    Tendsto (fun n => ell n * tail hd n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (ell_nn n) (tail_nn hd n))
    ?_ ((budget_zero d).comp (deep hd))
  filter_upwards [reach d 1] with n hn
  have hh := Real.log_le_log (Flux.side_pos _) (active hd hn).2.2.le
  exact mul_le_mul_of_nonneg_right (hh.trans (log_boundary d _)) (tail_nn hd n)

end Lumen
end Plaquette
