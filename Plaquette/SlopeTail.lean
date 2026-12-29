module

public import Plaquette.SlopeWave
public import Plaquette.SlopeCoeff
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A single summable majorant for each order on all real lines of a given direction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology PairLimit Height Harmonic Flux Horizon SpinWave
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K L β a : ℝ} {n m : ℕ} {f g : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

def Tail (a : ℝ) (f : Winding → ℝ) :=
  ∀ w, |f w| ≤ a * Real.exp (-2*size w)

theorem Tail.diff (hf : Tail a f) (hg : Tail a g) : Tail (a+a) (fun w => f w - g w) := by
  intro w
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (hf w) (hg w))

def cover (d : ℝ × ℝ) (m : ℕ) (a : ℝ) (w : Winding) :=
  (cost d m * a) * Horizon.shell w

theorem cover_sum (d : ℝ × ℝ) (m : ℕ) (a : ℝ) :
    Summable (cover d m a) := (Harmonic.shell_sum (s:=1) zero_lt_one).summable.mul_left _

theorem Tail.major (hf : Tail a f) (d : ℝ × ℝ) (m : ℕ) (w : Winding) :
    cost d m * Real.exp (size w) * |f w| ≤ cover d m a w := by
  refine (mul_le_mul_of_nonneg_left (hf w)
    (mul_nonneg (cost_nn d m) (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,cover,Horizon.shell]
  congr 2
  ring

theorem Tail.dom (hf : Tail a f) (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) (w : Winding) :
    ‖wave d m p t w * f w‖ ≤ cover d m a w := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (wave_bound ..) (abs_nonneg _)).trans (hf.major d m w)

theorem Tail.sum (hf : Tail a f) (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) :
    Summable (fun w => wave d m p t w * f w) :=
  Summable.of_norm_bounded (cover_sum d m a) (hf.dom d m p t)

def transform (f : Winding → ℝ) (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) :=
  ∑' w, wave d m p t w * f w

theorem Tail.step (hf : Tail a f) (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (transform f d m p) (transform f d (m+1) p t) t :=
  hasDerivAt_tsum (g:=fun w x => wave d m p x w * f w)
    (g':=fun w x => wave d (m+1) p x w * f w) (y₀:=0) (cover_sum d (m+1) a)
    (fun w x => (wave_step d m p w x).mul_const _) (fun w x => hf.dom d (m+1) p x w)
    (hf.sum d m p 0) t

end Slope
end Plaquette
