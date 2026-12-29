module

public import Plaquette.Located
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Projecting the delayed real pair onto the doublet at the centre of an 80-unit interval. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time
variable [Nonempty κ] {g t : ℝ}


def exposure (g : ℝ) (i : I) (a t b : ℝ) :=
  heat (G.ham g) a * G.flash g i t * heat (G.ham g) b

def snapshot (g : ℝ) (i : I) :=
  heat (G.ham g) 40 * G.east i * heat (G.ham g) 40

def sand (g : ℝ) (X : Sq κ) := heat (G.ham g) 2048 * X * heat (G.ham g) 2048

def exposeLocal (p : Bool) (a t b : ℝ) :=
  heat exactH a * switchedPulse p t * heat exactH b

theorem exposure_cost (hg : 0 ≤ g) {a b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (he : a+t+b = 80) (i : I) :
    G.Isolated g i 80 1 (G.exposure g i a t b) (exposeLocal (G.odd i) a t b) := by
  have hh := ((Isolated.free G i hg ha).times (G.flash_cost hg ht i)).times
    (Isolated.free G i hg hb)
  rw [he,one_mul,one_mul] at hh
  exact hh

def snapLocal (p : Bool) (t : ℝ) :=
  heat exactH 40 * (sieve * switchedPulse p t * sieve) * heat exactH 40

theorem snapshot_cost (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) :
    G.Isolated g i 80 1 (amplitude t • G.snapshot g i) (snapLocal (G.odd i) t) := by
  have ha := G.amplitude_cap hg ht i
  rw [← G.flash_corner] at ha
  have hf := Isolated.free G i hg (by norm_num : (0:ℝ) ≤ 40)
  have hh := (hf.times (Isolated.mark G g i ha)).times hf
  rw [show (40:ℝ)+0+40 = 80 by norm_num,one_mul,one_mul,G.flash_corner,Matrix.mul_smul,
    Matrix.smul_mul] at hh
  exact hh

theorem squeeze (s t : ℝ) (A : Op Orb) :
    sieve * (heat exactH s * A * heat exactH t) * sieve = sieve * A * sieve := by
  have he : sieve * heat exactH s = sieve := by
    have hd := congrArg Matrix.transpose (heat_kills H_sieve s)
    rwa [transpose_mul,heat_tr,exactSym.eq,(low_proj _).symm.eq] at hd
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc,heat_kills H_sieve]

theorem recenter (hg : 0 ≤ g) (hε : g ≤ 1/10^18) {a b : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : 0 ≤ b) (he : a+t+b = 80) (i : I) :
    Estimate (G.ham g) 4176 (1/10^10)
      (G.sand g (G.exposure g i a t b) - G.sand g (amplitude t • G.snapshot g i)) := by
  have hc : sieve * exposeLocal (G.odd i) a t b * sieve =
      sieve * snapLocal (G.odd i) t * sieve := by
    rw [exposeLocal,snapLocal,squeeze,squeeze,← Matrix.mul_assoc,← Matrix.mul_assoc,
      (low_proj _).idem,Matrix.mul_assoc _ sieve sieve,(low_proj _).idem]
  have hh := (G.exposure_cost hg ha ht hb he i).replace (G.snapshot_cost hg ht i)
    hg hε (by norm_num) le_rfl hc
  rw [show (2048:ℝ)+80+2048=4176 by norm_num] at hh
  exact hh

end Net
end Lattice
end Plaquette
