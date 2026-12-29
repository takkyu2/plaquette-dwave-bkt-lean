module

public import Plaquette.RoseWired
public import Plaquette.RoseExpense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The front, back and difference contractions satisfy the reflected moment tests. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)


def live (a : Fin n) (d : ℕ) (A : Pair T) (i : Edge a d × T) := ∃ e, A e i.2 ≠ 0

def Separate (U : S → Pair T) := ∀ s t i e f, U s e i ≠ 0 → U t f i ≠ 0 → s = t

omit [Fintype T] [DecidableEq T] [Fintype S] in
theorem separated (a : Fin n) (d : ℕ) (hu : Separate U) (s t : S) (i : Edge a d × T)
    (hs : live a d (U s) i) (ht : live a d (U t) i) : s = t := by
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ := ht
  exact hu _ _ _ _ _ he hf

theorem pin_wired (a : Fin n) (i : Cycle d) (hr : Function.Involutive r)
    (ha : Flip r A) (m : Bool) :
    Wired (routed a (i+1) r) (hit a) (pin a d A m)
      (layers a d A (leftAt i m)) (layers a d A (rightAt i m)) :=
  ⟨pin_left a i r A m,pin_right a i hr ha m⟩

theorem gap_wired (a : Fin n) (i : Cycle d) (hr : Function.Involutive r) (ha : Flip r A) :
    Wired (routed a (i+1) r) (hit a) (gapPin a d A)
      (layers a d A (i+1) - layers a d A (i+half d))
      (layers a d A i - layers a d A (i+half d+1)) :=
  (pin_wired a i hr ha false).sub (pin_wired a i hr ha true)

variable {φ : Form (Grid n d × T)} {P Y B w : ℝ}

theorem allow {X : Pair (Edge a d × T)} {x y : Pair (Grid n d × T)}
    (h : Wired (routed a b r) (hit a) X x y) (hs : Size (tint A) P D n d Y w)
    (ht : Test φ (layers a d A) B w) {c : ℝ} (hx : ht.weighs x c) (hy : ht.weighs y c)
    (e : Bool) (he : ∀ i, |X e i| ≤ |shoot a d A e (i.1.2,i.2)|) :
    Allows (routed a b r) (hit a) φ D (toll d Y w) (B * (c*c)) (live a d A) (X e) := by
  refine ⟨?_,toll_le hs e he,?_⟩
  · intro i hi
    refine ⟨e,fun hv => hi ?_⟩
    have hq := he i
    simp [shoot,hv] at hq
    exact hq
  · refine (le_abs_self _).trans ?_
    rw [h.size]
    exact ht.two hx hy e e

end Rose
end Surface
end Plaquette
