module

public import Plaquette.RushBar
public import Plaquette.RushWard
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The extensive Ward identity holds for any observable, including a product with another insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

variable (h : Kit H E A₀ B₀ C₀ R) {p w : Bool → ℂ}
include h
theorem Kit.ward (hw : ∀ i, A₀ i * W = p i.2 • (W * A₀ i))
    (hc : ∀ s, w s * (1-p s) = (t:ℂ)) (X : CM κ) :
    observe H W (test A₀ B₀ C₀ w * X) - ↑(count ι*t) * observe H W X =
      ∑ i : ι × Bool, w i.2 * observe H W (C₀ i.1 * kick false X (B₀ i)) := by
  rw [test,Finset.sum_mul,map_sum]
  simp_rw [fun i => single (h.shift i) (hw i) (C₀ i.1) X (w i.2),hc]
  rw [Finset.sum_add_distrib,add_sub_right_comm]
  suffices he : (∑ i : ι × Bool, (t:ℂ) * observe H W (A₀ i * C₀ i.1 * X)) =
      ↑(count ι*t) * observe H W X by rw [he,sub_self,zero_add]
  rw [Fintype.sum_prod_type]
  have ht (i : ι) : (∑ s : Bool, (t:ℂ) * observe H W (A₀ (i,s) * C₀ i * X)) =
      ↑t * observe H W X := by
    rw [Fintype.sum_bool,add_comm,← mul_add,← map_add,← add_mul,← add_mul,h.total,one_mul]
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,count,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

end Charge
end Plaquette
