module

public import Plaquette.IntraFirst
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Off-diagonal pair contractions vanish. The remaining exact sum is the mean spin engine. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Intra
open Duo
variable {e f : J × J}

theorem unequal (hb : Back M) (hl : Matches l U d) (hne : e ≠ f) :
    let P := (board hb l).full.P
    P * lie (blade M l U d e) (halfPort M l f) * P = 0 := by
  by_cases h : e.1 = f.1
  · have hj : e.2 ≠ f.2 := fun k => hne (Prod.ext h k)
    refine other_zero (split hb e) hl (gate_pass hb l _) (full_gate hb l _) ?_
    exact clear_far (hb (by simp [left,right])) (hb (by simp [right,hj])) _ _
  refine edge_zero (split hb e) hl (gate_pass hb l _) (full_gate hb l _) ?_
  exact clear_far (hb (by simp [left,h])) (hb (by simp [left,right])) _ _

theorem diagonal_term (hb : Back M) (hl : Matches l U d) (γ : ℝ) (e : J × J) :
    let E := (board hb l).full
    E.P * (extra M l U d γ e + (∑ f, lie (blade M l U d e) (halfPort M l f))) * E.P =
      -E.op (turn e.1 e.2 (Local.J l U d) (anis l U d) γ) := by
  dsimp only
  rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,
    sum_eq_single_of_mem e (mem_univ _) (fun f _ hf => unequal hb hl (Ne.symm hf))]
  rw [blade,halfPort,equal_edge (split hb e) hl (gate_pass hb l _) (gate_pass hb l _)
      (full_gate hb l _) (full_gate hb l _),← add_mul,← mul_add,Matrix.mul_assoc,
    extra,left,right,inner_cut hb,mul_neg,Corner.left]

theorem full_second [Nonempty J] (hb : Back M) (hl : Matches l U d) (γ : ℝ) :
    let E := (board hb l).full
    E.P * (V M l U d γ + lie (S M l U d)
      (T M + (1/2:ℝ) • lie (S M l U d) (core M l U d))) * E.P =
        -E.op (engine J (Local.J l U d) (anis l U d) γ) := by
  dsimp only
  rw [average hb hl,V,S,lie_scale,lie_smul,smul_smul,unit_sq,lie_first]
  simp only [lie_last]
  rw [← smul_add,← sum_add_distrib,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]
  simp only [diagonal_term hb hl,sum_neg_distrib,← map_sum,smul_neg,← map_smul]
  rw [Fintype.sum_prod_type,turn_total]

theorem compressed [Nonempty J] (hb : Back M) (hl : Matches l U d) (γ g β : ℝ) :
    let E := (board hb l).full
    E.P * ((-β) • approx2 (S M l U d) (core M l U d) (T M) (V M l U d γ) g) * E.P =
      E.op (engine J ((β*g^2)*Local.J l U d) ((β*g^2)*anis l U d) γ) := by
  dsimp only
  rw [approx2,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.mul_assoc _ (_+_),
      add_mul,core_low hb hl,Matrix.smul_mul,first hb hl,smul_zero,zero_add,mul_zero,
      zero_add,Matrix.mul_smul,Matrix.smul_mul,full_second hb hl,smul_smul,neg_mul,
      neg_smul,smul_neg,neg_neg,← map_smul,scale_engine]

end Intra

end Cellar
end Plaquette
