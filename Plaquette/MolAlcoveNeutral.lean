module

public import Plaquette.MolAlcovePeg
public import Plaquette.Phasor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Algebra of perturbations whose low block commutes with both local swaps. -/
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
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

namespace Neutral
variable {v : Orb ↪ ι} {f : Amplify (Fock ι) τ} {B C S : Sq τ}

theorem zero (v : Orb ↪ ι) (f : Amplify (Fock ι) τ) (l : Levels) :
    Neutral v f l 0 := by intro a b; rw [mul_zero,zero_mul];exact Commute.zero_left _

theorem central (h : ∀ A, Commute B (ambient v f A)) : Neutral v f l B := by
  intro a b
  have he : Commute (ambient v f (low l)) (ambient v f (peg l a b)) := by
    rw [Commute,SemiconjBy,← map_mul,← map_mul,peg_left,peg_right]
  exact (he.mul_left (h _)).mul_left he

theorem add (h : Neutral v f l B) (u : Neutral v f l C) : Neutral v f l (B+C) := by
  intro a b
  rw [mul_add,add_mul]
  exact (h _ _).add_left (u _ _)

theorem sum {α : Type} {D : α → Sq τ} {s : Finset α} (h : ∀ i ∈ s, Neutral v f l (D i)) :
    Neutral v f l (∑ i ∈ s, D i) := by
  intro a b
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Commute.sum_left _ _ _ fun i hi => h i hi a b

theorem smul (h : Neutral v f l B) (a : ℝ) : Neutral v f l (a • B) := by
  intro b c
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact (h _ _).smul_left _

theorem tr (h : Neutral v f l B) : Neutral v f l Bᵀ := by
  intro a b
  have he := congrArg Matrix.transpose (h b a).eq.symm
  simp only [transpose_mul,← ambient_adj,
    (low_proj l).symm.eq,peg,transpose_vecMulVec,← mul_assoc _ Bᵀ] at he
  exact he

theorem factor (h : Neutral v f l B) (hc : ∀ A, Commute S (f.op A)) : Neutral v f l (S*B) := by
  intro a b
  have he (A : Op Orb) : Commute S (ambient v f A) := hc _
  rw [← mul_assoc,← (he _).eq,mul_assoc S,mul_assoc S]
  exact (he _).mul_left (h _ _)

theorem even (h : Neutral v f l B) : Neutral v f l (symmPart B) :=
  (h.smul _).add (h.tr.smul _)

end Neutral

end Alcove
end Mol
end Plaquette
