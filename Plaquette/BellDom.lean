module

public import Plaquette.BellBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential tails for convolutions. Every translated one-bond majorant is summable. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

open Theta

theorem bell_drop {d t : ℝ} (hd : 0 ≤ d) (ht : d ≤ t) (k : ℤ) :
    |Theta.bell t k| ≤ toll (-d) k := by
  rw [abs_of_nonneg (bell_nonneg ..),Theta.bell,toll,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (abs_sq_le k) hd,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (k:ℝ))]

theorem toll_shift {d : ℝ} (hd : 0 ≤ d) (k m : ℤ) :
    toll (-d) (k-m) ≤ toll d m * toll (-d) k := by
  rw [toll,toll,toll,← Real.exp_add,Real.exp_le_exp,Int.cast_sub]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub (k:ℝ) (m:ℝ)) hd]

theorem con_drop {d t : ℝ} (hd : 0 ≤ d) (ht : d ≤ t) (N : ℕ) (F : ℤ → ℝ) (k : ℤ) :
    |con N F (Theta.bell t) k| ≤ Theta.price d N F * toll (-d) k := by
  rw [con,Theta.price,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bell_drop hd ht _).trans (toll_shift hd _ _)) (abs_nonneg _)

theorem toll_sum {d : ℝ} (hd : 0 < d) (b : ℤ) (M : ℝ) :
    Summable (fun k => M * toll (-d) (k-b)) :=
  ((Equiv.subRight b).summable_iff.mpr (sum_shell hd).summable).mul_left _

def decay (a : ℝ) := Theta.rate (Theta.low a)

theorem decay_mem (ha : Big a) : 0 < decay a ∧ decay a ≤ Theta.low a := by
  have hh := Width.low_pos ha
  exact ⟨rate_pos hh,by unfold decay Theta.rate;linarith⟩

theorem crop_drop (ha : Big a) (hz : z ∈ interval a) (i : ℕ) (k : ℤ) :
    |crop a i z k| ≤ 2 * toll (-(decay a)) k := by
  obtain ⟨hd,hq⟩ := decay_mem ha
  rw [crop,Width.as_bell ha hz]
  refine (con_drop hd.le (hq.trans (Width.limits ha hz).1) _ _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (toll_pos ..).le)
  have hh := (Width.envelope ha hz i).trans ((ha.power (-1990)).le_one (by decide))
  exact (price_lift ..).trans (by unfold decay;linarith only [hh])

theorem crop_limit (hu : Draw a z u) (ha : Big a) (he : Tendsto e atTop atTop) (k : ℤ) :
    Tendsto (fun i => crop a (e i) (u i) k) atTop (𝓝 (Theta.bell (target a) k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun j => norm_nonneg _) ?_ ((Width.uniform ha).comp he)
  intro j
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact Width.approximate ha (hu.within j) _ _

end Circuit

end Seed
end Plaquette
