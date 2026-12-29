module

public import Plaquette.IrisSquare
public import Plaquette.IrisOrient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The original electronic cells have the square character, with both molecular orientations included. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Sevenfold
open Molecule


def inner (r m : ℕ) (b : Bool) : Inside r m ≃ Inside r m :=
  ((Equiv.refl _).prodCongr ((swapCopy m).prodCongr (slots b))).sumCongr
    (((Equiv.refl _).prodCongr (reorder m b)).sumCongr
      ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (wires m b))))

def lift (z : Bead r) (a : Copy m) (l : Link Atom) : Link (Orb r m) :=
  ((z,a,l.1),(z,a,l.2.1),l.2.2)

theorem fixed (r m : ℕ) (U d μ t α g C ν : ℝ) (b : Bool) :
    Fixed (rotate r m b) (model r m U d μ t α g C ν) := by
  refine ⟨potential U d μ t α g C ν b,?_,wires m b,fun a e => via b _ _ _ e⟩
  intro n x
  apply links _ (inner r m b)
  rintro (⟨z,a,k⟩|⟨z,e⟩|⟨u,i,e⟩)
  · rcases core_image b a.1 d t k with h|h
    · exact Or.inl (congrArg (lift z (swapCopy m a)) h)
    exact Or.inr (congrArg (lift z (swapCopy m a)) h)
  · exact internal (g / Real.sqrt (M m)) b z e
  exact Or.inl (via b (between r m g C) (nodeAlong u i.castSucc) (nodeAlong u i.succ) e)

theorem symmetry (r m : ℕ) (U d μ t α g C ν : ℝ) :
    Character (model r m U d μ t α g C ν) (corner r) := by
  refine character _ _ (rotate r m) (fun _ => swapCopy m) ?_ (fixed r m U d μ t α g C ν)
  intro b i j
  change ((none,swapCopy m i,Sum.inl (turn b j)) : Orb r m) =
    (none,swapCopy m i,Sum.inl (action b j))
  rw [turn_at]

end Sevenfold

theorem d_wave : DWave := ⟨spin,Four.symmetry,Sevenfold.symmetry⟩

end Iris
end Plaquette
