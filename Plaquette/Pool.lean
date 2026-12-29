module

public import Plaquette.ColdLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Join independent kinds of initial choices. The owner contact allows one harmonic per bond and one per dual site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

def parallel (H : Contact α) (K : Contact β) : Contact (α ⊕ β) where
  hit := Sum.elim (fun i => Sum.elim (H.hit i) (fun _ => False))
    (fun j => Sum.elim (fun _ => False) (K.hit j))
  self x := by cases x with
    | inl i => exact H.self _
    | inr j => exact K.self _
  symm := by
    rintro (i|i) (j|j) h
    · exact H.symm h
    · exact False.elim h
    · exact False.elim h
    · exact K.symm h

def owner (α : Type) : Contact (α × ℤ) where
  hit x y := x.1 = y.1
  self _ := rfl
  symm h := h.symm

structure Pool (n : ℕ) (α : Type) where
  gate : Contact α
  list : Finset α
  label : α → Label n
  value : α → Word n
  degree : α → ℕ
  wt : ℝ → α → ℂ

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

def join (F : Pool n α) (G : Pool n β) : Pool n (α ⊕ β) where
  gate := parallel F.gate G.gate
  list := F.list.disjSum G.list
  label := Sum.elim F.label G.label
  value := Sum.elim F.value G.value
  degree := Sum.elim F.degree G.degree
  wt z := Sum.elim (F.wt z) (G.wt z)

def rated (F : Pool n α) (a s z : ℝ) :=
  raisePrice F.label (Choices.weight a) (boost a) F.degree (price s F.value (F.wt z))

structure Safe (F : Pool n α) (a s z p : ℝ) : Prop where
  layout : Layout F.gate F.label F.list F.value
  distinct : Exclusive F.gate F.list F.value
  rank : ∀ i ∈ F.list, 1 ≤ F.degree i
  budget : LocalSum 0 F.list F.label (F.rated a s z) p

def Plain (F : Pool n α) := ∀ i ∈ F.list, (F.value i).2 = 0
def Higher (F : Pool n α) := ∀ i ∈ F.list, 2 ≤ F.degree i
def Smooth (F : Pool n α) (S : Set ℝ) := ∀ i ∈ F.list, ContinuousOn (fun x => F.wt x i) S

theorem Higher.join (hf : F.Higher) (hg : G.Higher) : (F.join G).Higher := by
  rintro (i|j) h
  · exact hf _ (by simpa [Pool.join] using h)
  exact hg _ (by simpa [Pool.join] using h)

theorem Smooth.join (hf : F.Smooth S) (hg : G.Smooth S) : (F.join G).Smooth S := by
  rintro (i|j) h
  · exact hf i (by simpa [Pool.join] using h)
  exact hg j (by simpa [Pool.join] using h)

theorem Safe.book (g : F.Safe a s z p) (h : p ≤ tiny) :
    Catalogue a s F.gate F.label F.list F.value (F.wt z) F.degree :=
  ⟨g.layout,g.distinct,g.rank,g.budget.mono h⟩

end Pool

end Seed
end Plaquette
