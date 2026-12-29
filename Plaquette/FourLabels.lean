module

public import Plaquette.MergeSpeed
public import Plaquette.SwapTags
public import Plaquette.GramCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Two ordered pairs of electronic insertions. The order of the two pairs is immaterial. -/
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


abbrev Duo (κ α : Type) := Bool → α → Sq κ

def four (X Y : Duo κ α) : Fin 4 → α → Sq κ := ![X false,X true,Y false,Y true]

def front : Fock (Fin 4) := {0,1}
def back : Fock (Fin 4) := {2,3}
def exchangeLabels : Fin 4 ≃ Fin 4 :=
  ⟨(·+2),(·+2),by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem all_labels : (univ : Fock (Fin 4)) = insert 0 (insert 1 back) := by decide
theorem labels_flip : exchangeLabels.finsetCongr front = back := by decide
theorem labels_all : exchangeLabels.finsetCongr univ = univ := by decide

theorem sign_front : reSign Fin.val exchangeLabels front = 1 := by
  norm_num [reSign,Wedge.sign,Wedge.inversion,front,exchangeLabels]

theorem sign_all : reSign Fin.val exchangeLabels univ = 1 := by
  norm_num [reSign,Wedge.sign,Wedge.inversion,Fin.prod_univ_succ,exchangeLabels]

namespace Slice

variable (a : Slice C κ α) (l : List α) (X Y : Duo κ α) (n : ℕ)

def vacuum := a.coefficient Fin.val (four (0:Duo κ α) 0) l ∅ n
def singleV := a.coefficient Fin.val (four X 0) l front n
def doubleV := a.coefficient Fin.val (four X Y) l univ n

theorem empty_v (F : Fin 4 → α → Sq κ) :
    a.coefficient Fin.val F l ∅ n = a.vacuum l n := by
  let e := Equiv.refl (Fin 4)
  have he := swap_vec Fin.val e (markScale (four (0:Duo κ α) 0) (dt n))
    (markScale F (dt n)) (a.dilute (dt n)) Fin.val_injective (subdivide n l) ∅ (by simp)
  simpa [coefficient,vacuum,reSign,Wedge.sign,Equiv.finsetCongr_apply] using he

theorem front_v :
    a.coefficient Fin.val (four X Y) l front n = a.singleV l X n := by
  let e := Equiv.refl (Fin 4)
  have hh : ∀ i ∈ front, markScale (four X Y) (dt n) (e i) = markScale (four X 0) (dt n) i := by
    intro i hi; simp [front] at hi; rcases hi with rfl|rfl <;> rfl
  have he := swap_vec Fin.val e _ _ (a.dilute (dt n)) Fin.val_injective (subdivide n l) front hh
  have ht : reSign Fin.val e front = 1 := by norm_num [reSign,Wedge.sign,Wedge.inversion,front,e]
  rw [ht,one_smul,show e.finsetCongr front = front by decide] at he
  exact he

theorem back_v :
    a.coefficient Fin.val (four X Y) l back n = a.singleV l Y n := by
  have hh : ∀ i ∈ front, markScale (four X Y) (dt n) (exchangeLabels i) =
      markScale (four Y 0) (dt n) i := by
    intro i hi; simp [front] at hi; rcases hi with rfl|rfl <;> rfl
  have he := swap_vec Fin.val exchangeLabels _ _ (a.dilute (dt n)) Fin.val_injective
    (subdivide n l) front hh
  rw [sign_front,one_smul,labels_flip] at he
  exact he

theorem doubleV_sym : a.doubleV l X Y n = a.doubleV l Y X n := by
  have hh : ∀ i ∈ univ, markScale (four X Y) (dt n) (exchangeLabels i) =
      markScale (four Y X) (dt n) i := by
    intro i _; fin_cases i <;> rfl
  have he := swap_vec Fin.val exchangeLabels _ _ (a.dilute (dt n)) Fin.val_injective
    (subdivide n l) univ hh
  rw [sign_all,one_smul,labels_all] at he
  exact he

end Slice

end Surface
end Plaquette
