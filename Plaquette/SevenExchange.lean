module

public import Plaquette.PrismTransfer
public import Plaquette.SevenGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Odd-orbital exchange in the canonical site frames of the two orientations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

open Prism
variable {U d μ t α : ℝ}

structure DataAt (U d μ t α : ℝ) where
  six : Vec
  eight : Vec
  E : ℝ
  u : Verified (h U d μ t α) six eight E
  rates : Couplings
  xy : ∀ r, rates.Jw r = planar (clean_of u) six eight r
  zz : ∀ r, rates.Zw r = vertical (clean_of u) six eight r

theorem couplings (p : Region U d μ t α) : Nonempty (DataAt U d μ t α) := by
  obtain ⟨x,y,E,u⟩ := doublet p
  obtain ⟨q,a,b⟩ := rate_bounds u p
  exact ⟨⟨x,y,E,u,q,a,b⟩⟩

theorem molecular_exchange (p : Region U d μ t α) :
    ∃ (x y : Vec) (E : ℝ) (P : Couplings) (c : Bool → ℝ)
      (R : Bool → Bool → Bool → Op Orb),
      Verified (h U d μ t α) x y E ∧
      (66.5 < P.J ∧ P.J < 69.7) ∧ (0.004 < P.j ∧ P.j < 0.051) ∧
      (1.10 < P.v ∧ P.v < 1.25) ∧ (0.01 < P.w ∧ P.w < 0.11) ∧
      (∀ r m n, joint (Prism.energy (h U d μ t α) E) (R r m n) = T r (pairLow x y m n)) ∧
      (∀ r a f m n, -br (pairLow x y a f) (T r (R r m n)) =
        stateMatrix P (c r) r a f m n) := by
  obtain ⟨⟨x,y,E,u,P,a,b⟩⟩ := couplings p
  exact ⟨x,y,E,P,offsetCost (clean_of u) x y,
    fun r m n => green (clean_of u).symm (T r (pairLow x y m n)),u,
    P.scale,P.pair,P.length,P.stagger,inverse_on u,projected u a b⟩

end Seven
end Plaquette
