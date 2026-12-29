module

public import Plaquette.PadFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Mixed response kernel on planar test functions. No spatial stationarity or interchange of operators is assumed. -/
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
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

open Time.Band
namespace Sheet


def bracket (K : Board d → Board d → ℝ) (u v : Signal d) :=
  ∑ i, ∑ j, u i*v j*K i j

def light (g : ℝ) (x : Board d) :=
  (1/64:ℝ) • ∑ i, (network hd hn).centered g (x,i)

theorem cell_light (g : ℝ) (w : Signal d) :
    packet hd hn g w = mix w (light hd hn g) := by
  rw [packet,mix,mix,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [light,smul_smul,Finset.smul_sum]
  simp only [squareWeight,Nat.cast_ofNat,show w x / 64 = w x * (1/64:ℝ) by ring]

def matrix (g β : ℝ) (x y : Board d) :=
  fluctuating ((network hd hn).ham g) β (light hd hn g x) (localTest hd hn g y)

theorem cross_bracket (g β : ℝ) (w v : Signal d) :
    cross hd hn g β w v = bracket (matrix hd hn g β) w v := by
  rw [cross,cell_light,probes]
  simp only [mix,bracket,matrix,fluctuating,Time.pair,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Finset.sum_div,
    ← sum_sub_distrib]
  -- Trace linearity can produce the factors in reverse order.
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {k : ℕ}

theorem switch_terms (x y : Board d) (hk : k ≤ d) (K : Board d → Board d → ℝ) :
    (∑ z, bracket K (shifted x y k z) (shifted x y (k+1) z)) =
      ∑ z, bracket K (shifted x y (k+1) z) (shifted x y k z) := by
  unfold bracket
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [← Finset.sum_mul,← Finset.sum_mul,shifted_comm x y i j (by omega : k ≤ d+1) (by omega : k+1 ≤ d+1)]

theorem decompose (K : Board d → Board d → ℝ) (u v : Signal d) :
    bracket K (u-v) (u+v) =
      bracket K u u - bracket K v v + bracket K u v - bracket K v u := by
  simp only [bracket,Pi.sub_apply,Pi.add_apply,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def fluctuations (g β : ℝ) (x y : Board d) (k : ℕ) :=
  ∑ z, cross hd hn g β (shifted x y k z) (shifted x y k z)

theorem fluct_step (g β : ℝ) (x y : Board d) (hk : k ≤ d) :
    fluctuations hd hn g β x y k - fluctuations hd hn g β x y (k+1) =
      ∑ z, cross hd hn g β (shifted x y k z - shifted x y (k+1) z)
        (shifted x y k z + shifted x y (k+1) z) := by
  simp only [fluctuations,cross_bracket,decompose,sum_sub_distrib,sum_add_distrib]
  rw [switch_terms x y hk,add_sub_cancel_right]

end Sheet

end Crystal
end Plaquette
