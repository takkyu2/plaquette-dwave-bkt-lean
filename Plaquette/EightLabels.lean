module

public import Plaquette.TagPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Disjoint left and right copies of the four labels with order preserved on both sides. -/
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
abbrev Eight := Bool × Fin 4

def inject (b : Bool) : Fin 4 ↪ Eight :=
  ⟨fun i => (b,i),fun _ _ e => (Prod.mk.inj e).2⟩

@[simp] theorem inject_apply (b : Bool) (i : Fin 4) : inject b i = (b,i) := rfl

def rank (x : Eight) := (if x.1 then 4 else 0) + x.2.val

theorem inj : Function.Injective rank := by
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c <;> simp [rank] at he ⊢ <;> omega

theorem left :
    leftTags (Prod.fst : Eight → Bool) univ = univ.map (inject false) := by
  ext ⟨b,i⟩
  cases b <;> simp [leftTags]

theorem right :
    rightTags (Prod.fst : Eight → Bool) univ = univ.map (inject true) := by
  ext ⟨b,i⟩
  cases b <;> simp [rightTags]

theorem order_keep (b : Bool) (i : Fin 4) (s : Fock (Fin 4)) :
    signAt rank (inject b i) (s.map (inject b)) = signAt Fin.val i s := by
  rw [Wedge.sign_eq,Wedge.sign_eq,prod_map]
  refine prod_congr rfl fun j _ => ?_
  have he : ∀ a : ℕ, Wedge.flip (a+j.val) (a+i.val) = Wedge.flip j.val i.val := by
    intro a; unfold Wedge.flip; split_ifs <;> first | rfl | omega
  exact he (if b then 4 else 0)

theorem no_swaps : shuffle Prod.fst rank univ = 1 := by
  rw [shuffle,left,right,prod_map]
  refine prod_eq_one fun i _ => ?_
  rw [Wedge.sign_eq,prod_map]
  refine prod_eq_one fun j _ => ?_
  have he : ¬rank (inject true j) < rank (inject false i) := by
    simp [rank];omega
  rw [Wedge.flip,ite_eq_right he]

def twinTags (F : Fin 4 → α → Sq κ) := fun (i : Eight) => F i.2

theorem erase_eq (b : Bool) (s : Fock (Fin 4)) (i : Fin 4) :
    (s.map (inject b)).erase (inject b i) = (s.erase i).map (inject b) := by
  ext ⟨c,j⟩
  cases b <;> cases c <;> simp [eq_comm]

theorem embedded (a : Slice C κ α) (F : Fin 4 → α → Sq κ) (l : List α) (x : Paths C l)
    (b : Bool) (s : Fock (Fin 4)) :
    a.history rank (twinTags F) l x (s.map (inject b)) = a.history Fin.val F l x s := by
  induction l generalizing s with
  | nil => simp [Slice.history]
  | cons u l ih =>
    obtain ⟨c,x⟩ := x
    simp only [Slice.history_cons,Slice.addSlot]
    rw [ih]
    have he : Slice.marks rank (twinTags F) u (a.history rank (twinTags F) l x) (s.map (inject b)) =
        Slice.marks Fin.val F u (a.history Fin.val F l x) s := by
      rw [Slice.marks,Slice.marks,sum_map]
      refine sum_congr rfl fun i hi => ?_
      rw [erase_eq,ih,order_keep]
      rfl
    rw [he]

theorem embedded_vec (a : Slice C κ α) (F : Fin 4 → α → Sq κ) (l : List α)
    (b : Bool) (n : ℕ) :
    a.coefficient rank (twinTags F) l (univ.map (inject b)) n = a.coefficient Fin.val F l univ n := by
  funext x
  exact congrArg Matrix.trace (embedded (a.dilute (dt n)) (markScale F (dt n)) _ x b univ)

end Octet

end Surface
end Plaquette
