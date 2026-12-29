module

public import Plaquette.ElbowInk
public import Plaquette.BarkSample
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
namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q d c : ℕ} {P : Tuning} {B : Provision c r m q}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

theorem summable_ink (hr : 2 ≤ r) (hm : 2*q+1 < m+1) (P : Tuning) (f g : ℕ → Copy m) (X) :
    Summable (ink hr hm n P f g X univ) := by
  let G := layout n hr
  let L := installAll n r m
  exact Stem.abs_roll (r:=r) (g:=Cellar.Wire.extract P G (offsets hm) L (tape r f g X))
    (Cellar.Wire.extract_laurent P G (offsets hm) L (tape r f g X) _)

theorem Window.ink_correct (hl : Usable l) (hn : 2*l.length ≤ side n) :
    Correct l (ink h.length B.population n P f g) (hub P r m q) P.β (corner r (f 0)) (corner r (g 0))
      (scaleD P * common h.length P n m q) := by
  intro p j hj
  have hd := different hl hn p
  have hu : Elbow.start l p ≠ Elbow.stop l p := by
    unfold Elbow.start Elbow.stop
    split
    · exact hd
    exact hd.symm
  have ht := target_pair h.length B.population h.ok (tape r f g {first l p}) hu hj
  rw [ink]
  cases he : sign p.1 <;> simpa only [leftLabel,rightLabel,Elbow.start,Elbow.stop,he,
    tape_joint,mem_singleton,hd.symm,ite_true,ite_false,Bool.false_eq_true] using ht

end Track
end Plaquette
