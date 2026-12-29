module

public import Plaquette.MolAlcoveTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! A peak in the total charge distribution cannot be two or more electrons from the prescribed density. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

structure Crystal (f : Amplify (Space n r m) τ) (l : Levels)
    (U d β b : ℝ) (Y : Sq τ) : Prop where
  ground : Matches l U d
  mild : Mild β b
  nn : 0 ≤ b
  near : ∀ (x : Site n) (z : Face r m), ∃ W, Bound W b ∧
    (∀ A, Commute (Y - ambient (fixture x z) f (base l U d) - W) (ambient (fixture x z) f A)) ∧
    Neutral (fixture x z) f l W

variable [Nonempty τ] (h : Crystal f l U d β b Y) (hs : State ((-β) • Y) (slice f j))
  (ht : Crest.Cheap (weights f ((-β) • Y)) j)
include h hs ht

theorem pair_down (hj : 6.2 * tiles n r m ≤ j) :
    Real.exp (-40) * weights f ((-β) • Y) j < weights f ((-β) • Y) (j-2) := by
  by_contra! hm
  have he (x : Site n) (z : Face r m) :
      mean ((-β) • Y) (slice f j) (ambient (fixture x z) f numberOp) ≤ 6.14 := by
    obtain ⟨W,hw,hc,hn⟩ := h.near x z
    obtain ⟨h₁,h₂⟩ := poor (k:=-2) (fixture x z) f h.ground false true
      (by norm_num [Mol.count]) hs (by simpa [sub_eq_add_neg] using hm) ht h.mild hw h.nn hc hn
    linarith only [h₁,h₂,(numbers (fixture x z) f hs l).1]
  have hh := sum_le_sum (s:=univ) (fun p : Tiles n r m => fun _ => he p.1 p.2)
  rw [fixed_charge hs,sum_const,card_univ,nsmul_eq_mul,← tiles] at hh
  linarith only [hh,hj,tiles_pos n r m]

theorem pair_up (hj : (j:ℝ) ≤ 7.8 * tiles n r m) :
    Real.exp (-40) * weights f ((-β) • Y) j < weights f ((-β) • Y) (j+2) := by
  by_contra! hm
  have he (x : Site n) (z : Face r m) :
      7.85 ≤ mean ((-β) • Y) (slice f j) (ambient (fixture x z) f numberOp) := by
    obtain ⟨W,hw,hc,hn⟩ := h.near x z
    obtain ⟨h₁,h₂⟩ := poor (k:=2) (fixture x z) f h.ground true false
      (by norm_num [Mol.count]) hs hm ht h.mild hw h.nn hc hn
    linarith only [h₁,h₂,(numbers (fixture x z) f hs l).2]
  have hh := sum_le_sum (s:=univ) (fun p : Tiles n r m => fun _ => he p.1 p.2)
  rw [fixed_charge hs,sum_const,card_univ,nsmul_eq_mul,← tiles] at hh
  linarith only [hh,hj,tiles_pos n r m]

end Alcove
end Mol
end Plaquette
