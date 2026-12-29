module

public import Plaquette.DuplexMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Directional derivatives of every Fourier mode, including the odd electronic windings. -/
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

def freq (d : ℝ × ℝ) (w : Winding) := ((w false:ℝ)/2)*d.1 + ((w true:ℝ)/2)*d.2

def wave (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) (w : Winding) :=
  Real.cos (freq p w + t * freq d w + (m:ℝ) * (Real.pi/2)) * freq d w ^ m

theorem wave_zero (d p : ℝ × ℝ) (t : ℝ) :
    wave d 0 p t = jointWave (p.1 + t*d.1) (p.2 + t*d.2) := by
  funext w
  simp only [wave,jointWave,freq,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
  congr 1
  ring

theorem wave_step (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (w : Winding) (t : ℝ) :
    HasDerivAt (fun x => wave d m p x w) (wave d (m+1) p t w) t := by
  have hh := ((((hasDerivAt_id' t).mul_const (freq d w)).const_add (freq p w)).add_const
    ((m:ℝ) * (Real.pi/2))).cos.mul_const (freq d w ^ m)
  simp only [wave,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,Real.cos_add_pi_div_two,
    pow_succ] at hh ⊢
  convert hh using 1
  ring

def cost (d : ℝ × ℝ) (m : ℕ) := (|d.1|+|d.2|)^m * m.factorial

theorem cost_nn (d : ℝ × ℝ) (m : ℕ) : 0 ≤ cost d m := by unfold cost;positivity

theorem freq_bound (d : ℝ × ℝ) (w : Winding) :
    |freq d w| ≤ (|d.1|+|d.2|)*size w := by
  unfold freq
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),add_mul]
  rw [mul_comm _ |d.1|,mul_comm _ |d.2|]
  unfold size
  have ha := abs_nonneg (w false:ℝ)
  have hb := abs_nonneg (w true:ℝ)
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))

theorem wave_bound (d : ℝ × ℝ) (m : ℕ) (p : ℝ × ℝ) (t : ℝ) (w : Winding) :
    |wave d m p t w| ≤ cost d m * Real.exp (size w) := by
  rw [wave,abs_mul,abs_pow]
  refine (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans ?_
  apply (pow_le_pow_left₀ (abs_nonneg _) (freq_bound d w) m).trans
  rw [mul_pow,cost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (size_nn w) m)

end Slope
end Plaquette
