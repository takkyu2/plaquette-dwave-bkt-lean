module

public import Plaquette.CostSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the truncation of the physical labels after taking the inverse. At each fixed torus this is an ordinary pair of iterated limits. -/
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

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def exactSum (a : ℝ) (F : Errors n) (x y : Site n) (w : Winding) :=
  ∑' j : Height.Sector x y w, ∑ A ∈ univ.powerset, value a F A j.val

def partialSum (a : ℝ) (N : ℕ) (F : Errors n) (x y : Site n) (w : Winding) :=
  ∑ A ∈ univ.powerset, ∑ b ∈ box A N, F A b * swatch a A b Theta.point x y w

theorem budget.value_sum (hf : budget a F) (ha : Big a)
    (x y : Site n) (w : Winding) (A : Part n) :
    Summable fun j : Height.Sector x y w => value a F A j.val :=
  Summable.of_norm_bounded ((bill_sum ha x y w).mul_left (small a ^ A.card))
    (fun j => by rw [Real.norm_eq_abs];exact hf.value_le ha A _)

theorem budget.take (hf : budget a F) (ha : Big a) (x y : Site n) (w : Winding) :
    Tendsto (fun i => partialSum a i F x y w) atTop (𝓝 (exactSum a F x y w)) := by
  rw [exactSum,Summable.tsum_finsetSum (fun A _ => hf.value_sum ha x y w A)]
  simp only [partialSum,← window_eq ha]
  refine tendsto_finsetSum _ fun A _ => tendsto_tsum_of_dominated_convergence
    (hf.value_sum ha x y w A).norm (fun j => ?_) (Eventually.of_forall fun i j => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Circuit.eventually_grid (e:=id) tendsto_id (cut A j.val)] with i hi
    change cut A j.val ∈ grid (Bond n) i at hi
    rw [window,ite_eq_left (mem_box.mpr ⟨cut_on A j.val,mem_grid.mp hi⟩)]
    rfl
  unfold window
  split
  · exact le_rfl
  rw [norm_zero];exact norm_nonneg _

def setup (a : ℝ) (N i : ℕ) (F : Errors n) (x y : Site n) (w : Winding) :=
  (kit n N (Theta.breadth i)).sums a load (store F (inverse a i)) x y w

theorem Inputs.take (hf : Inputs F) (ha : Big a) (N : ℕ) (x y : Site n) (w : Winding) :
    Tendsto (fun i => setup a N i F x y w) atTop (𝓝 (partialSum a N F x y w)) := by
  simp only [setup,hf.opened,partialSum]
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun b hb =>
    (invert ha (mem_box.mp hb).1 x y w).const_mul _

end Coat

end Seed
end Plaquette
