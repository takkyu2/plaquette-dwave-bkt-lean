module

public import Plaquette.CutSpur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Time-smeared insertions couple to the symmetric species channel at their exact metric cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


def lamp (v : Station ι) : Bins.Field (Fock ι) :=
  fun q k b => merge v false (.inl (duet k b)) q

def ink (l : Levels) (δ : ℝ) (v : I → Station ι) (i : Label I N m) :=
  pen l δ i.2.1 i.2.2 (lamp (v i.1))

theorem ink_odd (l : Levels) (δ : ℝ) (v : I → Station ι) (i : Label I N m) :
    OddD (Mirror.parity ι) (ink l δ v i) :=
  fun _ _ => (merge_grade ..).scale _

variable (S : Solid n) (a : Fin n) (b : Cycle d)

theorem lamp_stage (hd : 0 < d) (x : Grid n d) :
    lamp (stage x) = (S.data hd).strand x := by
  funext q k u
  change _ = stem (seat (x,false)) q k u + stem (seat (x,true)) q k u
  simp only [lamp,merge,Local.polarity,Bool.false_eq_true,ite_false,one_smul,signal_eq,stage,
    stem,sprig,seat_field,source]
  rfl

def flux (g δ : ℝ) := Real.sqrt (δ * (g * Optic.face S.ξ S.ζ))
def feed (g δ : ℝ) (i : Label (Face a d) N m) (c : Bool) :=
  ray S.l δ (flux S g δ)⁻¹ i.2.1 i.2.2.2.2 (entrance a i c)

theorem flux_pos (hg : 0 < g) (hδ : 0 < δ) : 0 < flux S g δ :=
  Real.sqrt_pos.2 (mul_pos hδ (mul_pos hg (lt_of_lt_of_le (by norm_num)
    (face_bound S.complement S.off).1)))

theorem feed_metric (hg : 0 < g) (hδ : 0 < δ) (N m d : ℕ) :
    Signals (circle N m) (feed S a (d:=d) g δ) (Optic.metric δ S.ξ S.ζ g) := by
  have he : (flux S g δ)⁻¹ ^ 2 = Optic.metric δ S.ξ S.ζ g := by
    rw [inv_pow,flux,Real.sq_sqrt,Optic.metric,mul_assoc]
    exact (Real.sqrt_pos.mp (flux_pos S hg hδ)).le
  rw [← he]
  exact rays ..

def panel (g β δ : ℝ) (N m : ℕ) :=
  board S g a b (durationAt (N:=N) (m:=m) β δ)

theorem feed_coupled (hg : 0 < g) (hδ : 0 < δ) (β : ℝ) (i : Label (Face a d) N m) :
    Coupled (panel S a b g β δ N m) (feed S a g δ i)
      (ink S.l δ (desk a) (raiseLabel (Surface.rim d) i)) := by
  intro c z
  rw [feed,ray_insert]
  cases z with
  | none => simp only [ink,pen,tag,Bins.mark,zero_smul]
  | some z =>
    have hp : (panel S a b g β δ N m).pass (some z) (entrance a i c) =
        flux S g δ • lamp (desk a (Surface.rim d i.1)) i.2.2.1 i.2.2.2.1 c := rfl
    rw [hp,inv_smul_smul₀ (flux_pos S hg hδ).ne']
    rfl

end Fold


end Dimer
end Mol
end Plaquette
