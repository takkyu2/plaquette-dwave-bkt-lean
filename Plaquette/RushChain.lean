module

public import Plaquette.RushBlock
public import Plaquette.RushOrbit
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Concatenating charged factors, including repeated orbitals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [Fintype J] {E : J → CM κ} {X₀ Y₀ : ι → CM κ} {p q r : Bool}

theorem Chain.mul (hx : Chain E p X₀ a) (hy : Chain E q Y₀ b) :
    Chain E (p ^^ q) (fun i => X₀ i * Y₀ i) (a+b) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_,?_,?_,?_,hx.join hy⟩
  · intro i
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hx.norm i)).trans
      (hy.norm i))
  · intro i
    refine (sum_le_sum fun j _ => kick_mul p q (E j) (hx.norm i) (hy.norm i)).trans ?_
    rw [Finset.sum_add_distrib,add_comm a]
    exact add_le_add (hy.row i) (hx.row i)
  · intro j
    refine (sum_le_sum fun i _ => kick_mul p q (E j) (hx.norm i) (hy.norm i)).trans ?_
    rw [Finset.sum_add_distrib,add_comm a]
    exact add_le_add (hy.col j) (hx.col j)
  intro s A
  refine (sum_le_sum fun i _ => lite p q s A (hx.norm i) (hy.norm i)).trans ?_
  rw [Finset.sum_add_distrib,add_mul,add_comm (a*_)]
  exact add_le_add (hy.first ..) (hx.first ..)

variable [DecidableEq J]
theorem restricted (f : ι → J) (hf : Function.Injective f) {Q : J → ℝ} (hq : ∀ i, 0 ≤ Q i) :
    ∑ i, Q (f i) ≤ ∑ j, Q j := by
  rw [← sum_image (f:=Q) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hq _

theorem generator {f : ι → J × Bool} (hf : Function.Injective f) :
    Chain basic true (fun i => basic (f i)) 1 := by
  have ho := basics J
  refine ⟨zero_le_one,fun _ => basic_norm _,?_,?_,?_,?_⟩
  · intro i
    simpa only [variation,kick_flip true _ (basic (f i))] using ho.var (f i)
  · intro i
    exact (restricted f hf (Q:=fun j => ‖kick true (basic j) (basic i)‖)
      (fun _ => norm_nonneg _)).trans (ho.var i)
  · intro s A
    rw [one_mul]
    simpa only [err,Bool.true_and,variation] using
      restricted f hf (Q:=fun j => ‖kick s (basic j) A‖) (fun _ => norm_nonneg _)
  intro s A
  simp only [pairCost,err,anti,Bool.not_true,Bool.false_and,even_kick]
  refine le_trans (b:=0) (sum_nonpos fun i _ => sum_nonpos fun j _ => ?_) (by
    simpa using var_nn (basic (ι:=J)) s A)
  split <;> simp

end Charge
end Plaquette
