module

public import Plaquette.HeatChange
public import Plaquette.HeatGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison rules on time segments. The two words may contain
sums and arbitrary signed insertions, and all estimates are relative to the original heat flow. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


structure Splice (H : Sq κ) (d t c : ℝ) (X Y : Sq κ) : Prop where
  exactCost : Estimate H t c X
  error : Estimate H t ((Real.exp (t*d)-1)*c) (X-Y)

namespace Splice
variable {H A B X Y : Sq κ} {t s a b d : ℝ}

theorem bound (hx : Splice H d t a X Y) : Estimate H t (Real.exp (t*d) * a) Y := by
  have he := hx.exactCost.minus hx.error
  rw [sub_sub_cancel] at he
  exact he.mono (by linarith)

theorem add (hx : Splice H d t a X Y) (ha : Splice H d t b A B) :
    Splice H d t (a+b) (X+A) (Y+B) := by
  refine ⟨hx.exactCost.plus ha.exactCost,?_⟩
  rw [add_sub_add_comm,mul_add]
  exact hx.error.plus ha.error

theorem scale (hx : Splice H d t a X Y) (r : ℝ) :
    Splice H d t (|r| * a) (r • X) (r • Y) := by
  refine ⟨hx.exactCost.smul r,?_⟩
  rw [← smul_sub,mul_left_comm]
  exact hx.error.smul _

theorem neg (hx : Splice H d t a X Y) : Splice H d t a (-X) (-Y) := by
  refine ⟨hx.exactCost.neg,?_⟩
  rw [neg_sub_neg]
  simpa only [neg_sub] using hx.error.neg

theorem times (hx : Splice H d s a X Y) (ha : Splice H d t b A B) :
    Splice H d (s+t) (a*b) (X*A) (Y*B) := by
  refine ⟨hx.exactCost.times ha.exactCost,?_⟩
  have he := (hx.error.times ha.exactCost).plus (hx.bound.times ha.error)
  rw [show X*A - Y*B = (X-Y)*A + Y*(A-B) by rw [sub_mul,mul_sub]; abel]
  exact he.mono (by rw [add_mul,Real.exp_add]; exact le_of_eq (by ring))

theorem many {ι : Type} {c : ι → ℝ} {F G : ι → Sq κ} {u : Finset ι}
    (h : ∀ i ∈ u, Splice H d t (c i) (F i) (G i)) :
    Splice H d t (∑ i ∈ u, c i) (∑ i ∈ u, F i) (∑ i ∈ u, G i) := by
  refine ⟨Estimate.many (fun i hi => (h i hi).exactCost),?_⟩
  rw [← sum_sub_distrib,Finset.mul_sum]
  exact Estimate.many (fun i hi => (h i hi).error)

variable [Nonempty κ]

theorem mark (H : Sq κ) (d : ℝ) (ha : ‖A‖ ≤ a) : Splice H d 0 a A A := by
  refine ⟨Estimate.insert H ha,?_⟩
  simp only [zero_mul,Real.exp_zero,sub_self]
  exact Estimate.zero H _

theorem flow (H : Sq κ) (ht : 0 ≤ t) (ha : ‖A‖ ≤ d) :
    Splice H d t 1 (heat H t) (heat (H-A) t) := by
  refine ⟨Estimate.free H ht,?_⟩
  rw [mul_one]
  simpa only [neg_sub] using (Estimate.change_heat H ht ha).neg

end Splice

end Time

end Lattice
end Plaquette
