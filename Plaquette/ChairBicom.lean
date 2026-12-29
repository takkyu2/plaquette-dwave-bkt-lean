module

public import Plaquette.ChairPull
public import Plaquette.ChairSweep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Algebraic double commutant for any included full matrix algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

namespace Lift
variable (F : CM ι →ₐ[ℂ] CM κ)

theorem unit_trace [Nonempty ι] (i j : ι) :
    (F (Matrix.single i j 1)).trace =
      if i = j then (Fintype.card κ:ℂ) / Fintype.card ι else 0 := by
  have ht := trace_peel (Z:=1) F (Matrix.single i j 1) (fun _ => Commute.one_left _)
  rw [mul_one,Matrix.trace_one] at ht
  by_cases h : i=j
  · subst j; simp [ht,div_eq_mul_inv,mul_comm]
  rw [ht,trace_single_eq_of_ne _ _ _ h,zero_div,zero_mul,ite_eq_right h]

def decode (X : CM κ) := ∑ i, ∑ j,
    (F (Matrix.single j i 1) * X).trace • (Matrix.single i j 1 : CM ι)

theorem undouble [Nonempty ι] {X : CM κ} (hc : ∀ A, Commute X (sweep F A)) :
    ((Fintype.card κ:ℂ)/Fintype.card ι) • X = F (decode F X) := by
  have he : (∑ i, ∑ j, fun B => X * F (Matrix.single i j 1) * B * F (Matrix.single j i 1)) =
    ∑ i, ∑ j, fun B => F (Matrix.single i j 1) * B * (F (Matrix.single j i 1) * X) := by
    funext B
    simpa only [sweep,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc,Finset.sum_apply] using
      (hc B).eq
  have hv := congrArg (pull κ) he
  simp only [map_sum,pull_mix] at hv
  simp only [unit_trace,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true,
    ← smul_sum,← Finset.mul_sum,← map_sum,sum_single_one,map_one,mul_one] at hv
  simpa only [decode,map_sum,map_smul] using hv

theorem bicom [Nonempty ι] [Nonempty κ] {X : CM κ}
    (hc : ∀ Y, (∀ B, Commute (F B) Y) → Commute X Y) :
    ∃ B, X = F B := by
  let c := (Fintype.card κ:ℂ)/Fintype.card ι
  have hn : c ≠ 0 := div_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)
  refine ⟨c⁻¹ • decode F X,?_⟩
  rw [map_smul,← undouble F (fun A => hc _ (sweep_all F A)),inv_smul_smul₀ hn]

end Lift

end Cellar.Wire
end Plaquette
