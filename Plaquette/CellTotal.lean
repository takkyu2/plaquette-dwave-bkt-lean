module

public import Plaquette.CellVoltage
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Regroup the complete bipartite exchange exactly, including the compensating scalar. -/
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

def turn (i j : J) (t q γ : ℝ) :=
  Crown.cross (tag (false,i) up) (tag (true,j) up)
    (tag (false,i) axial) (tag (true,j) axial) t q γ

variable [Nonempty J]

theorem tag_sum (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (b : Bool) (A : Sq Bool) : ∑ i, tag (b,i) A = pop J • group J b A := by
  rw [group_average,smul_smul,mul_inv_cancel₀ (pop_pos J).ne',one_smul]

theorem tag_sum_tr (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (b : Bool) (A : Sq Bool) : ∑ i, (tag (b,i) A)ᵀ = pop J • (group J b A)ᵀ := by
  rw [← transpose_sum,tag_sum,transpose_smul]

theorem turn_total (t q γ : ℝ) :
    (pop J)⁻¹ • ∑ i : J, ∑ j : J, turn i j t q γ = engine J t q γ := by
  have hs (X : Double J) : ∑ _i : J, X = pop J • X := by
    simp only [sum_const,card_univ,pop,Nat.cast_smul_eq_nsmul]
  have he : ∑ i : J, ∑ j : J, turn i j t q γ = pop J • engine J t q γ := by
    simp only [turn,Crown.cross,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,
      ← Finset.mul_sum,← Finset.sum_mul,tag_sum,tag_sum_tr,hs]
    rw [engine,Crown.cross]
    simp only [Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [he,smul_smul,inv_mul_cancel₀ (pop_pos J).ne',one_smul]

omit [Nonempty J] in
theorem scale_engine (J : Type) [Fintype J] [DecidableEq J] (t q γ b : ℝ) :
    b • engine J t q γ = engine J (b*t) (b*q) γ := by
  unfold engine Crown.cross
  module

end Cellar
end Plaquette
