module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Central binomial coefficients in the estimated trace of the square-root Green function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

def u (j : ℕ) : ℝ := (j.centralBinom:ℝ) / 4^j

@[simp] theorem u_zero : u 0 = 1 := by simp [u]

theorem u_pos (j : ℕ) : 0 < u j :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)

theorem u_rel (j : ℕ) :
    (2*(j:ℝ)+2) * u (j+1) = (2*j+1) * u j := by
  have he : ((j:ℝ)+1) * (Nat.centralBinom (j+1):ℝ) =
      2 * (2*j+1) * j.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [u,u,pow_succ]
  field_simp
  linarith only [he]

theorem u_next (j : ℕ) : u (j+1) = u j * ((2*(j:ℝ)+1)/(2*j+2)) := by
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  linarith only [u_rel j]

theorem u_small (j : ℕ) : (3*(j:ℝ)+1)*u j^2 ≤ 1 := by
  induction j with
  | zero => simp
  | succ j he =>
    rw [u_next]
    push_cast
    apply le_trans _ he
    have hp := sq_nonneg (u j)
    field_simp
    nlinarith only [hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hp]

theorem u_sqrt (j : ℕ) : u j ≤ 1/√(3*j+1) := by
  rw [le_div_iff₀ (by positivity)]
  have he : (u j * √(3*j+1))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
    exact u_small j
  nlinarith only [he]

theorem u_zero_limit : Tendsto u atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (3:ℝ)*j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [Nat.cast_nonneg (α:=ℝ) j])
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact squeeze_zero (fun j => (u_pos j).le) u_sqrt
    (by simp only [one_div]; exact (Real.tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop)

def toll (j : ℕ) := (u (2*j+2) + 2*u (2*j+1) + u (2*j))/2
def rest (j : ℕ) := 4*((j:ℝ)+3/32)*u (2*j)*u j^2

theorem toll_pos (j : ℕ) : 0 < toll j := by
  unfold toll
  have := u_pos (2*j)
  have := u_pos (2*j+1)
  have := u_pos (2*j+2)
  positivity

theorem rest_pos (j : ℕ) : 0 < rest j := by
  unfold rest
  have := u_pos (2*j)
  have := u_pos j
  positivity


end Light
end Crystal
end Plaquette
