module

public import Plaquette.MolPaintCell
public import Plaquette.Bicolor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Both physical angles and independent electronic signs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Flux Harmonic

variable (c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)) (n : ℕ) (β : ℝ) (t : AnglesR)
def pan : Board (Labels n r m) n where
  p := pbit
  h := home c n
  v := fun e => axis c e.2 (t e.2) e
  home := symm_home c n
  edge := fun _ => rotor_symmetric _ _ _
  rest := center_keeps c
  hop := fun e => (painted c n e.2 (t e.2)).hop e

theorem pan_init (s : Finset (Bond n)) :
    dbl (gen (localGen c none β n) (edgeGen c none β) (signField s) (sweep (inR t))) =
      (-β) • (pan c n t).base s := by
  simp only [gen,localGen,edgeGen,dbl_add,dbl_sum,dbl_scale,dbl_real,transpose_smul,
    Board.base,Board.on,pan,home,axis,sweep,inR,Flux.wire,signField,smul_add,smul_sum]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  have he := dbl_sign (block none (transfer c e)) (tag s e) (weight e.2 e) (t e.2)
  rw [dbl_add] at he
  rw [← smul_add,he]


theorem pan_identity :
    (exp ((-β) • (pan c n t).base ∅)).trace = baseZ c n none β t := by
  have hk : valid (Mode n (Molecule.Orb r m)) none := by intro j e; contradiction
  rw [← pan_init,← dbl_exp,dbl_trace,plain_sign,baseZ_eq c n none β hk,← spread_one c none β hk,
    twin,linkTrace,liftR_one,mul_one]

def run (s : Finset (Bond n)) (B : Sq (RealIndex n r m)) :=
  linkTrace (localGen c none β n) (edgeGen c none β) B (signField s) (sweep (inR t))

theorem see_pan (s : Finset (Bond n)) (B : Sq (RealIndex n r m)) (z : ℂ) :
    (pan c n t).seen s β (dbl (z • liftR B)) = (↑(2 * (z * run c n β t s B).re) : ℂ) := by
  rw [Board.seen,← pan_init,← dbl_exp,← dbl_mul,Matrix.mul_smul,dbl_trace,trace_smul,smul_eq_mul]; rfl

end Seam
end Mol
end Plaquette
