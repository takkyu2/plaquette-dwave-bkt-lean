module

public import Plaquette.PetalSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Rotation and axial reflection preserve the local hopping tensor of each stack. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

open Crystal Mirror
variable (b : Bool) (δ g : ℝ) (x : Grid n d)

def face (N : ℕ) (b : Bool) : LocalLinks N ≃ LocalLinks N :=
  ((Equiv.refl _).prodCongr ((Four.faceMap b).prodCongr (Equiv.refl _))).sumCongr
    ((Equiv.refl _).prodCongr (lift b))

theorem ends_at (e : Fin 4 ⊕ Fin 2) :
    ((turn b (ends e).1,turn b (ends e).2) = ends (Four.faceMap b e) ∨
      (turn b (ends e).1,turn b (ends e).2) = (ends (Four.faceMap b e)).swap) := by
  revert b e
  decide

theorem amp (e : LocalLinks N) :
    (squares N δ g).amplitude (face N b e) = (squares N δ g).amplitude e := by
  rcases e with ⟨a,j|j,s⟩|e <;> rfl

theorem symmetric (i j : ι) : corrHop i j = corrHop j i := add_comm _ _

theorem mapCorr (p : ι ≃ ι) (i j : ι) :
    moveBy p (corrHop i j) = corrHop (p i) (p j) := by
  rw [corrHop,map_add,hopping,hopping,corrHop]

theorem edge_image (e : LocalLinks N) :
    let h := (squares N δ g).localEdge
    moveBy (relabel n d N b) (corrHop (x,(h e).1) (x,(h e).2)) =
      corrHop (x,(h (face N b e)).1) (x,(h (face N b e)).2) := by
  intro h
  rw [mapCorr]
  rcases e with ⟨a,j,s⟩|e
  · change corrHop (relabel n d N b (x,a,Local.slot (ends j).1 s))
        (relabel n d N b (x,a,Local.slot (ends j).2 s)) =
      corrHop (x,a,Local.slot (ends (Four.faceMap b j)).1 s)
        (x,a,Local.slot (ends (Four.faceMap b j)).2 s)
    rw [slot_at,slot_at]
    rcases ends_at b j with he|he
    · have h₁ : turn b (ends j).1 = (ends (Four.faceMap b j)).1 := congrArg Prod.fst he
      have h₂ : turn b (ends j).2 = (ends (Four.faceMap b j)).2 := congrArg Prod.snd he
      rw [h₁,h₂]
    have h₁ : turn b (ends j).1 = (ends (Four.faceMap b j)).2 := congrArg Prod.fst he
    have h₂ : turn b (ends j).2 = (ends (Four.faceMap b j)).1 := congrArg Prod.snd he
    rw [h₁,h₂, symmetric]
  rfl

end Solid
end Iris
end Plaquette
