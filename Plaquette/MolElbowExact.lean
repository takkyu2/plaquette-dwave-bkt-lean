module

public import Plaquette.MolElbowInk
public import Plaquette.MolBarkSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two specified physical d-wave operators occur in precisely the marked summand. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m d : ℕ} {c : ℝ} {P : Tuning} {B : Provision c r m}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

theorem summable_ink (hr : 2 ≤ r) (P : Tuning) (f g : ℕ → Copy m) (X) :
    Summable (ink hr n P f g X univ) := by
  let G := layout n hr
  let L := installAll n r m
  exact Stem.abs_roll (r:=r) (g:=Plaquette.Mol.Cellar.Wire.extract P G (allShifts m) L (tape r f g X))
    (Plaquette.Mol.Cellar.Wire.extract_laurent P G (allShifts m) L (tape r f g X) _)

theorem Window.ink_correct (hl : Usable l) (hn : 2*l.length ≤ side n) :
    Correct l (ink h.length n P f g) (hub P r m c) P.β (corner r (f 0)) (corner r (g 0))
      (scaleD P * common h.length P n m) := by
  intro p j hj
  have hd := different hl hn p
  have hu : Elbow.start l p ≠ Elbow.stop l p := by
    unfold Elbow.start Elbow.stop
    split
    · exact hd
    exact hd.symm
  have ht := target_pair h.length h.ok (tape r f g {first l p}) h.cheap.fixed hu hj
  rw [ink]
  cases he : sign p.1 <;> simpa only [leftLabel,rightLabel,Elbow.start,Elbow.stop,he,
    tape_joint,mem_singleton,hd.symm,ite_true,ite_false,Bool.false_eq_true] using ht

end Track
end Mol
end Plaquette
