module

public import Plaquette.HalfPhase
public import Plaquette.SourceCurrent
public import Plaquette.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Group the currents by one total seam flux in electron units. All sums are unconditional. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)


def winding (i : Bool) (j : Current n) : ℤ :=
  ∑ e, cross i (e,false) * j e

theorem seam_grade (i : Bool) (j : Current n) (z : ℂ) :
    phase j (z • seam i) = z * tone (winding i j) := by
  simp only [phase,seam,Pi.smul_apply,smul_eq_mul,winding,tone,
    Int.cast_sum,Int.cast_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def sectorSum (i : Bool) (m : ℤ) :=
  ∑' j : {j : Current n // winding i j = m}, loops c k β j.val

theorem expansion (hk : valid (Mode n P) k) (i : Bool) :
    Wave (phaseZ c n k β i) (fun m => sectorSum (n:=n) c k β i m) := by
  intro z
  simp only [sectorSum,Complex.ofReal_tsum]
  refine combine_mul (winding (n:=n) i) (fun j => (loops c k β j : ℂ))
    (fun m => Complex.exp (z*tone m)) ?_
  exact (electronic c k β hk (1 : RealOp P n k) (z • seam i)).congr_fun fun j => by
    rw [seam_grade]; rfl

theorem reflection (hk : valid (Mode n P) k) (i : Bool) (m : ℤ) :
    sectorSum (n:=n) c k β i (-m) = sectorSum (n:=n) c k β i m :=
  Complex.ofReal_inj.mp ((expansion c k β hk i).symmetric
    (twistedTrace_even _ _ (localGen_symm _ _ _ _) _) m)

theorem sector_sum (hk : valid (Mode n P) k) (i : Bool) :
    HasSum (sectorSum (n:=n) c k β i) (Z k (H c n) β) := by
  apply Complex.hasSum_ofReal.mp
  simpa only [zero_mul,Complex.exp_zero,one_mul,phaseZ_zero] using expansion c k β hk i 0

end Harmonic
end Plaquette
