module

public import Plaquette.EightLabels
public import Plaquette.PathGrade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The squared norm of a double insertion is the ordinary eight-label time-ordered trace. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ : Type} [Fintype κ] [DecidableEq κ]


namespace Octet

def doubled (P : Sq κ) (F : Fin 4 → α → Sq κ) :=
  sources P Prod.fst (twinTags F) (twinTags F)

theorem labels (P : Sq κ) (X Y : Duo κ α) (b : Bool) (j : Fin 4) :
    doubled P (four X Y) (b,j) = four (onSide P b X) (onSide P b Y) j := by
  fin_cases j <;> rfl

theorem even_left : Even ((univ.map (inject false)).card + (univ.map (inject true)).card) := by
  simp only [card_map,card_univ,Fintype.card_fin]; decide

theorem left_turn : turn (univ.map (inject false)) = 1 := by
  rw [turn,card_map,card_univ,Fintype.card_fin,show Nat.choose 4 2 = 6 by decide]
  norm_num

variable [Nonempty κ] {a : Slice C κ α} {P : Sq κ}

theorem limit {X Y : Duo κ α} (hg : Graded a P) (hx : OddD P X) (hy : OddD P Y) (l : List α) :
    Tendsto (fun n => Phase.size (a.doubleV l X Y n)) atTop
      (𝓝 ((jets a.rate rank (doubled P (four X Y)) l univ).trace)) := by
  have he : ∀ i u, Grade P (twinTags (four X Y) i u) (-1) := by
    rintro ⟨b,j⟩ u
    fin_cases j
    · exact hx false _
    · exact hx true _
    · exact hy false _
    · exact hy true _
  rw [doubled,merge_trace a P Prod.fst rank inj,no_swaps,one_mul,left,right]
  have hh := a.trace_limit P rank _ (twinTags (four X Y)) hg he l _ _ even_left
  simp only [embedded_vec,left_turn,one_mul] at hh
  exact hh

end Octet

end Surface
end Plaquette
