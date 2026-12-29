module

public import Plaquette.MolAlcoveNeutral
public import Plaquette.MolHeatPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Single-electron hops connecting two distinct molecules are neutral after low-space compression. -/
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

open Neutral
variable (f : Amplify (Space n r m) τ) (l : Levels) (x : Site n) (z : Face r m)

def spot (x : Site n) (z : Face r m) := install (fixture x z) false

theorem apart {y w : Site n} {p s : Face r m} (he : (y,p) ≠ (w,s)) :
    Mol.Apart (spot y p) (spot w s) := by
  have hd : ((y,p.1),p.2) ≠ ((w,s.1),s.2) := by
    intro h
    exact he (congrArg (fun q : Point n r × Copy m => (q.1.1,q.1.2,q.2)) h)
  exact fun i j t u => crossPlate hd i j t u

theorem hit {y : Site n} {p : Face r m} (he : (y,p) ≠ (x,z)) (i k : Orb) :
    Neutral (fixture x z) f l (f.op (hop order (fixture y p i) (fixture x z k))) := by
  have hx := (apart he).right (low_pass l) (act1 false i)
  have h0 : (spot x z).atSite (low l) * ((spot y p).atSite (act1 false i) *
      (spot x z).atSite (act1 true k)) * (spot x z).atSite (low l) = 0 := by
    rw [← mul_assoc,← hx.eq,mul_assoc,mul_assoc,← map_mul,← map_mul,low_act1,map_zero,mul_zero]
  simp only [spot,install_act,Plaquette.Lattice.modeOp,Bool.false_eq_true,ite_false,ite_true] at h0
  intro a b
  rw [ambient,AlgHom.comp_apply,← map_mul,← map_mul,hop,h0,map_zero]
  exact Commute.zero_left _

theorem separate_hop {y w : Site n} {p s : Face r m} (he : (y,p) ≠ (w,s))
    (i k : Orb) :
    Neutral (fixture x z) f l (f.op (hop order (fixture y p i) (fixture w s k))) := by
  by_cases ha : (w,s) = (x,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    exact hit f l _ _ he _ _
  by_cases hb : (y,p) = (x,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
    have hh := (hit f l y p ha k i).tr
    rw [← f.adj,hop,transpose_mul,transpose_transpose] at hh
    exact hh
  have hh (A : Op Orb) : Commute ((spot y p).atSite (act1 false i) *
      (spot w s).atSite (act1 true k)) ((spot x z).atSite A) :=
    (spot x z).comm (fun j t => (Lattice.turn_mul
      ((apart hb).symm j i t false) ((apart ha).symm j k t true)).symm) A
  exact Neutral.central fun A => by
    have ht := (hh A).map f.op
    simp only [spot,install_act,Plaquette.Lattice.modeOp,Bool.false_eq_true,ite_false,ite_true] at ht
    exact ht

end Alcove
end Mol
end Plaquette
