module

public import Plaquette.RoseOverlap
public import Plaquette.RoseSwap
public import Plaquette.RoseCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two split bilinears and their ordered surface matrix product. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {I J κ C α τ : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype τ] [DecidableEq τ]
    {H : α → Sq τ} {l : List α} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J} {Z : ℝ}

variable {X Y : Bool → Insert J} {v u : Atlas C l} {hf : Frame H F a P D p}

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}

def joint (l : List α) (f : E → Bool → Signal C α) (u v : Line E) (n : ℕ) :=
  (press l f v n)ᵀ * press l f u n

def valueAt {ι : Type} [Fintype ι] (x : ι → ℝ) (Z : ℝ) (A : Sq ι) := ((A *ᵥ x) ⬝ᵥ x) / Z

variable [Nonempty κ] [Nonempty τ]
omit [DecidableEq E]

theorem joint_margin (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (hz : 0 < Z) {u v w z : Line E} {N Q : ℝ}
    (hv : obs H l F Z (stamp p j v v) ≤ N) (hw : obs H l F Z (stamp p j w w) ≤ N)
    (hq : 0 ≤ Q) (ha : ∀ n, 0 < n → ‖liftR (shift (press l f u n) (press l f z n))‖ ≤ Q) :
    Margin (fun n => valueAt (slab a l D ∅ n) Z (joint l f u v n * joint l f w z n))
      (obs H l F Z (stamp p j u v * stamp p j w z)) (Q*N) := by
  have hv' := one_limit hf hc l v v Z
  have hw' := one_limit hf hc l w w Z
  refine Margin.of_le (two_limit hf hc l u v w z Z)
    (((hw'.add hv').div_const (2:ℝ)).const_mul Q) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (by linarith only [hw,hv]) hq
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he := swap (press_comm l f v z n) (Grove.slab a l D ∅ n) (ha n hn)
      (G:=press l f w n)
    rw [valueAt,joint,joint,← sub_div,abs_div,abs_of_pos hz]
    exact (div_le_div_of_nonneg_right he hz.le).trans_eq (by ring)

theorem joint_value (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (l : List α) (u v : Line E) (Z : ℝ) :
    Tendsto (fun n => valueAt (slab a l D ∅ n) Z (joint l f u v n)) atTop
      (𝓝 (obs H l F Z (stamp p j u v))) := by
  simp only [joint,valueAt,← mulVec_mulVec,turn]
  exact one_limit hf hc l u v Z

end Rose
end Surface
end Plaquette
