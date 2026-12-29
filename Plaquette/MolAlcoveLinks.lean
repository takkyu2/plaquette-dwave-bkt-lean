module

public import Plaquette.MolAlcoveHops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Every nonzero weak hop connects distinct molecules, in both orientations. -/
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
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

variable (f : Amplify (Space n r m) τ) (l : Levels) (x : Site n) (z : Face r m)
open Molecule (Atom viaF)
def origin (x : Site n) (u : Molecule.Orb r m) : Site n × Face r m := (x,u.1,u.2.1)

def mode (u : Molecule.Orb r m) (t : Bool) : Orb :=
  (spinMap u.2.1.1).symm (u.2.2,t)

theorem at_mode (y : Site n) (u : Molecule.Orb r m) (t : Bool) :
    fixture y (u.1,u.2.1) (mode u t) = (y,u,t) := by
  rw [fixture,mode,place_eq]
  simp

theorem bridge {y w : Site n} (a : Link (Molecule.Orb r m))
    (he : origin w a.2.1 ≠ origin y a.1) :
    Neutral (fixture x z) f l (f.op (move y w a)) := by
  rw [move,map_smul,map_sum]
  refine Neutral.smul (Neutral.sum fun t _ => ?_) _
  have hh := separate_hop f l x z (y:=w) (w:=y) (p:=(a.2.1.1,a.2.1.2.1))
    (s:=(a.1.1,a.1.2.1)) he (mode a.2.1 t) (mode a.1 t)
  rw [at_mode,at_mode] at hh
  exact hh

theorem inner (P : Tuning) (hr : 2 ≤ r) (c : ℝ) :
    Neutral (fixture x z) f l (f.op (linksInside P r m c x)) := by
  rw [linksInside,map_sum]
  refine Neutral.sum fun a _ => ?_
  suffices ht : Neutral (fixture x z) f l
      (f.op (move x x (Molecule.inside P.d P.l.t P.g c (.inr a)))) by
    rw [both,map_add,f.adj]
    exact ht.add ht.tr
  rcases a with (⟨u,i,j,k⟩|⟨b,i,a⟩)
  · by_cases h : order i < order j
    · refine bridge f l x z _ ?_
      exact fun he => h.ne (congrArg order (congrArg (fun u : Site n × Face r m => u.2.2) he.symm))
    simp only [Molecule.inside,viaF,h,ite_false,move,zero_mul,zero_div,neg_zero,zero_smul,map_zero]
    exact Neutral.zero _ _ _
  refine bridge f l x z _ ?_
  intro he
  have hd := start_diff hr (((x,b),i.castSucc) : Leg n r)
  rw [finish_next] at hd
  exact hd (congrArg (fun u : Site n × Face r m => (u.1,u.2.1)) he.symm)

theorem outer (P : Tuning) (c : ℝ) (e : Bond n) :
    Neutral (fixture x z) f l (f.op (transfer (hub P r m c) e)) := by
  rw [transfer,map_sum]
  refine Neutral.sum fun i _ => bridge f l x z _ ?_
  exact fun he => tip_ne e (congrArg Prod.fst he)

theorem phasor (P : Tuning) (c : ℝ) (e : Bond n) (a : ℂ) :
    Neutral (fixture x z) (doubled n r m) l
      (dbl (a • liftR (block none (transfer (hub P r m c) e)))) := by
  have he := (outer (doubled n r m) l x z P c e).factor
    (S:=multiply (RealIndex n r m) a) (fun A => by rw [doubled_op]; exact central_mul _ _)
  rwa [doubled_op,multiply_left] at he

theorem varying (P : Tuning) (c : ℝ) (w a : LinkField n) (e : Bond n) :
    Neutral (fixture x z) (doubled n r m) l (changeEdge (hub P r m c) w a e) := by
  rw [changeEdge,twoWay,dbl_transpose]
  exact ((phasor l x z P c e _).add (phasor l x z P c e _).tr).even

end Alcove
end Mol
end Plaquette
