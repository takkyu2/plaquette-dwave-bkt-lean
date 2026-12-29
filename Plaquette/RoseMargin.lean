module

public import Plaquette.RoseAllow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full unnormalized surface comparison with one factor of the block count. -/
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

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}
variable {S R : Type} [Fintype S] [Fintype R] {N Q : ℝ}
    {X Y : S × R → Line E} {O : Block S J} {φ : Form J} {L : S → E → Prop}

def kernel (l : List α) (f : E → Bool → Signal C α) (X Y : S × R → Line E) (n : ℕ) :=
  ∑ i, joint l f (X i) (Y i) n

def tol (S R : Type) [Fintype S] [Fintype R] (Q N : ℝ) :=
  2 * Q * N * (Fintype.card R)^2 * Fintype.card S

theorem tol_sum (S R : Type) [Fintype S] [Fintype R] [DecidableEq S] (Q N : ℝ) :
    (∑ i : S × R, ∑ k : S × R, (if i.1 = k.1 then 2*Q else 0)*N) = tol S R Q N := by
  have he (i : S × R) :
      (∑ k : S × R, (if i.1 = k.1 then 2*Q else 0)*N) = Fintype.card R * (2*Q*N) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [ite_mul]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,tol]
  ring

theorem value_sum {U ι : Type} [Fintype U] [Fintype ι] (x : ι → ℝ) (Z : ℝ) (M : U → Sq ι) :
    valueAt x Z (∑ i, M i) = ∑ i, valueAt x Z (M i) := by
  rw [valueAt,Matrix.sum_mulVec,sum_dotProduct,Finset.sum_div]; rfl

omit [DecidableEq E] in
theorem product_value {ι : Type} [Fintype ι] (x : ι → ℝ) (Z : ℝ) (M : E → Sq ι) :
    valueAt x Z ((∑ i, M i) * ∑ i, M i) = ∑ i, ∑ k, valueAt x Z (M i * M k) := by
  rw [Finset.sum_mul,value_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,value_sum]

variable [Nonempty κ] [Nonempty τ]

theorem Kit.margin (h : Kit p j (obs H l F Z) q Q N L X Y O)
    (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (hs : Signals l f q) (hz : 0 < Z) (hq : 0 ≤ Q) :
    Margin (fun n => valueAt (slab a l D ∅ n) Z (kernel l f X Y n * kernel l f X Y n))
      (-total (obs H l F Z) O O) (tol S R Q N) := by
  classical
  have he (i k : S × R) := joint_margin hf hc hz (h.right i).size (h.left k).size
    (show 0 ≤ if i.1 = k.1 then 2*Q else 0 by split <;> positivity) (h.bound hs i k)
  have ht := Margin.sum (fun i => Margin.sum (he i))
  rw [total,neg_neg,h.whole,Finset.sum_mul,map_sum,← tol_sum]
  simp only [kernel,product_value]
  simp only [Finset.mul_sum,map_sum]
  exact ht

end Rose
end Surface
end Plaquette
