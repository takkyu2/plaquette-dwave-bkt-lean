module

public import Plaquette.GrowCheck
public import Plaquette.IntegerGauss
public import Plaquette.ResistLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Factoring the Green function from the charged winding profile. Its inverse is never larger than L in the comparison window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

def gain (K : ℝ) (x y : Site n) := Real.exp (resistance x y / (2*K))
def wind (K : ℝ) (x y : Site n) (w : Winding) :=
  Real.exp (-(∑ i, Height.drift x y w i ^ 2)/(2*K))

theorem gain_pos (K : ℝ) (x y : Site n) : 0 < gain K x y := Real.exp_pos _
theorem wind_pos (K : ℝ) (x y : Site n) (w : Winding) : 0 < wind K x y w := Real.exp_pos _
theorem wind_le (hK : 0 < K) (x y : Site n) (w : Winding) : wind K x y w ≤ 1 := by
  rw [wind,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))
    (by positivity)

theorem gain_self (K : ℝ) (x : Site n) : gain K x x = 1 := by
  simp [gain,resistance_eq]

theorem wind_self (K : ℝ) (x : Site n) (w : Winding) : wind K x x w = shape K w := by
  simp only [wind,Fintype.sum_bool,Height.drift,sub_self,add_zero,shape,single,← Real.exp_add]
  congr 1
  ring

theorem gain_le (hK : 1344000 ≤ K) (x y : Site n) : gain K x y ≤ side n := by
  have hs : (1:ℝ) + R (x-y) ≤ side n := by
    exact_mod_cast show 1 + R (x-y) ≤ side n by
      have := R_size (x-y); unfold side at *; omega
  rw [gain,← Real.le_log_iff_exp_le (Flux.side_pos _),div_le_iff₀ (by linarith)]
  refine (resistance_upper x y).trans ?_
  rw [mul_comm]
  exact mul_le_mul (Real.log_le_log (by positivity) hs) (by linarith) (by norm_num)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (R (x-y))]))

theorem gain_pay (a z : ℝ) (x y : Site n) (w : Winding) :
    gain (Theta.root a z ^ 2) x y * ‖Seed.Circuit.pay a z x y w‖ =
      wind (Theta.root a z ^ 2) x y w := by
  rw [Seed.Circuit.pay,weight_norm,field_cost,gain,wind,← Real.exp_add]
  congr 1
  ring

end Horizon
end Plaquette
