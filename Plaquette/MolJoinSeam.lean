module

public import Plaquette.MolStablePair
public import Plaquette.JoinSeam
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Identification of the seam with a half-period shift of the two-angle series. -/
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
variable {P : Cellar.Wire.Tuning} {c₀ : ℝ}
theorem wave_sign {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) (B : RealOp P n none)
    {p : AnglesR} (hp : placed c none β B p) (a : Bool) (z : Angles) :
    twin c none β B (stepMark a + sweep z) =
      Complex.exp (extra p z) * twin c none β B (stepMark a + traceField z) := by
  have hk : valid (Mode n P) none := by intro j e; contradiction
  have hh := electronic c none β hk B
  refine (hh _).unique (((hh (stepMark a + traceField z)).mul_left _).congr_fun ?_)
  intro j
  by_cases he : coeff c none β B j = 0
  · simp [he]
  rw [phase_plus,phase_plus,spread_degree,funext (hp j he),← add_assoc,Complex.exp_add]
  ring

theorem unit_extra (p t : AnglesR) : ‖Complex.exp (extra p (inR t))‖ = 1 := by
  simp [Harmonic.extra,inR,Complex.norm_exp,Complex.mul_re]

variable (c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)) (n : ℕ) (β : ℝ)

theorem run_net (B : Sq (RealIndex n r m)) {p : AnglesR} (hp : placed c none β B p)
    (a : Bool) (x : AnglesR) :
    ‖twin c none β B (traceField (angles (half a + irot x))) -
      twin c none β B (traceField (angles (irot x)))‖ =
    ‖run c n β (fun i => 2*x i) (Odd.rim n a) B - run c n β (fun i => 2*x i) ∅ B‖ := by
  have hk : valid (Mode n (Molecule.Orb r m)) none := by intro j e; contradiction
  let t : AnglesR := fun i => 2*x i
  have he : run c n β t (Odd.rim n a) B = twin c none β B (stepMark a + sweep (inR t)) := by
    rw [run,twin,linkTrace,linkTrace,gen_mark]
  have hh : run c n β t ∅ B = twin c none β B (sweep (inR t)) := by rw [run,plain_sign]; rfl
  rw [half_trace,angles_irot,he,hh,wave_sign c B hp,lift_angles c none β hk B p hp,
    ← mul_sub,norm_mul,unit_extra,one_mul]

end Seam
end Mol
end Plaquette
