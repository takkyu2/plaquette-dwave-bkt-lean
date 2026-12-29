module

public import Plaquette.FourLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The exact Gram limit for all four ways to distribute the pairs across the cut. -/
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


def sides (b c : Bool) : Fin 4 → Bool := ![b,b,c,c]

theorem side_left (b c : Bool) :
    leftTags (sides b c) univ =
      if b then if c then ∅ else back else if c then front else univ := by
  cases b <;> cases c <;> decide

theorem side_right (b c : Bool) :
    rightTags (sides b c) univ =
      if b then if c then univ else front else if c then back else ∅ := by
  cases b <;> cases c <;> decide

theorem side_shuffle (b c : Bool) : shuffle (sides b c) Fin.val univ = 1 := by
  rw [shuffle,side_left,side_right]
  cases b <;> cases c <;> norm_num [front,back,Wedge.sign_eq,Wedge.flip]

theorem turn_front : turn front = -1 := by norm_num [turn,front,Nat.choose]
theorem turn_back : turn back = -1 := by norm_num [turn,back,Nat.choose]
theorem turn_all : turn (univ : Fock (Fin 4)) = 1 := by norm_num [turn,Nat.choose]

def onSide (P : Sq κ) (b : Bool) (X : Duo κ α) : Duo (κ × κ) α :=
  fun q u => if b then P ⊗ₖ X q u else (X q u * P) ⊗ₖ (1:Sq κ)

def quartet (H : α → Sq κ) (l : List α) (X Y : Duo κ α) :=
  (jets H Fin.val (four X Y) l univ).trace

def OddD (P : Sq κ) (X : Duo κ α) := ∀ q u, Grade P (X q u) (-1)

theorem on_sides (P : Sq κ) (b c : Bool) (X Y : Duo κ α) :
    four (onSide P b X) (onSide P c Y) = sources P (sides b c) (four X Y) (four X Y) := by
  funext i; fin_cases i <;> rfl

namespace Slice
variable (a : Slice C κ α) (P : Sq κ) (l : List α) (X Y : Duo κ α)

def coefficient4 (b c : Bool) (n : ℕ) :=
  match b,c with
  | false,false => a.doubleV l X Y n ⬝ᵥ a.vacuum l n
  | false,true => -(a.singleV l X n ⬝ᵥ a.singleV l Y n)
  | true,false => -(a.singleV l Y n ⬝ᵥ a.singleV l X n)
  | true,true => a.vacuum l n ⬝ᵥ a.doubleV l X Y n

theorem measure4 (b c : Bool) (n : ℕ) :
    a.coefficient4 l X Y b c n =
    turn (leftTags (sides b c) univ) *
      (a.coefficient Fin.val (four X Y) l (leftTags (sides b c) univ) n ⬝ᵥ
       a.coefficient Fin.val (four X Y) l (rightTags (sides b c) univ) n) := by
  rw [side_left,side_right]
  have hh : turn (∅:Fock (Fin 4)) = 1 := by simp [turn]
  cases b <;> cases c <;>
    simp only [coefficient4,ite_true,Bool.false_eq_true,ite_false,hh,turn_front,turn_back,
      turn_all,neg_one_mul,one_mul,empty_v,front_v,back_v,doubleV]

theorem quartet_limit [Nonempty κ] (hg : Graded a P) (hx : OddD P X) (hy : OddD P Y)
    (b c : Bool) :
    Tendsto (a.coefficient4 l X Y b c) atTop
      (𝓝 (quartet a.rate l (onSide P b X) (onSide P c Y))) := by
  have ha : ∀ i u, Grade P (four X Y i u) (-1) := by
    intro i u; fin_cases i
    · exact hx false _
    · exact hx true _
    · exact hy false _
    · exact hy true _
  have he : Even ((leftTags (sides b c) univ).card + (rightTags (sides b c) univ).card) := by
    rw [← card_union_of_disjoint (tags_disjoint _ _),tags_union,card_univ,Fintype.card_fin]
    exact ⟨2,rfl⟩
  rw [quartet,on_sides,merge_trace _ _ _ _ Fin.val_injective,side_shuffle,one_mul]
  exact (a.trace_limit P Fin.val _ _ hg ha l _ _ he).congr'
    (Filter.Eventually.of_forall fun n => (a.measure4 l X Y b c n).symm)

end Slice

end Surface
end Plaquette
