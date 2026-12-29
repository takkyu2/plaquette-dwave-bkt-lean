module

public import Plaquette.IrisHam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Simultaneous point group of every four-site plaquette, including diagonal hopping and arbitrary copy weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}


namespace Four
open Square

def rotate (r m : ℕ) (b : Bool) : Orb r m ≃ Orb r m :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (turn b))

def edge (b : Bool) : Fin 4 ≃ Fin 4 :=
  if b then turn true else Equiv.neg _

def faceMap (b : Bool) : (Fin 4 ⊕ Fin 2) ≃ (Fin 4 ⊕ Fin 2) :=
  (edge b).sumCongr (Equiv.swap 0 1)

theorem rim (b : Bool) (d : ℝ) (z : Bead r) (a : Copy m) (e : Fin 4 ⊕ Fin 2) :
    act (rotate r m b) (face d z a e) = face d z a (faceMap b e) ∨
    act (rotate r m b) (face d z a e) = rev (face d z a (faceMap b e)) := by
  rcases e with j|j
  · have he : (turn b j = edge b j ∧ turn b (j+1) = edge b j+1) ∨
        (turn b j = edge b j + 1 ∧ turn b (j+1) = edge b j) := by
      revert b j; decide
    change ((z,a,turn b j),(z,a,turn b (j+1)),(1:ℝ)) =
          ((z,a,edge b j),(z,a,edge b j+1),1) ∨
         ((z,a,turn b j),(z,a,turn b (j+1)),(1:ℝ)) =
          ((z,a,edge b j+1),(z,a,edge b j),1)
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> first | left; rfl | right; rfl
  let first (j : Fin 2) : Fin 4 := ⟨j.val,by omega⟩
  let last (j : Fin 2) : Fin 4 := ⟨j.val+2,by omega⟩
  let u := Equiv.swap (0:Fin 2) 1
  have he : (turn b (first j) = first (u j) ∧ turn b (last j) = last (u j)) ∨
      (turn b (first j) = last (u j) ∧ turn b (last j) = first (u j)) := by
    revert b j; decide +revert
  change ((z,a,turn b (first j)),(z,a,turn b (last j)),d) =
          ((z,a,first (u j)),(z,a,last (u j)),d) ∨
         ((z,a,turn b (first j)),(z,a,turn b (last j)),d) =
          ((z,a,last (u j)),(z,a,first (u j)),d)
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> first | left; rfl | right; rfl

def wireMap (m q : ℕ) (b : Bool) : Channel m q ≃ Channel m q :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (turn b)))

def inner (r m q : ℕ) (b : Bool) : Inside r m q ≃ Inside r m q :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (faceMap b))).sumCongr
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
      ((Equiv.refl _).prodCongr (turn b)))).sumCongr
      ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (wireMap m q b))))

theorem fixed (r m q : ℕ) (U d g lam μ : ℝ) (b : Bool) :
    Fixed (rotate r m b) (model r m q U d g lam μ) := by
  refine ⟨fun j => rfl,?_,wireMap m q b,fun a e => rfl⟩
  intro n x
  apply links _ (inner r m q b)
  rintro (⟨z,a,e⟩|⟨z,i,j,l⟩|⟨a,i,e⟩)
  · exact rim b d z a e
  · left; rfl
  left; rfl

theorem symmetry (r m q : ℕ) (U d g lam μ : ℝ) :
    Character (model r m q U d g lam μ) (corner r) := by
  refine character _ _ (rotate r m) (fun _ => Equiv.refl _) ?_ (fixed r m q U d g lam μ)
  intro b i j
  change ((none,i,turn b j) : Orb r m) = (none,i,action b j)
  rw [turn_at]

end Four

end Iris
end Plaquette
