module

public import Plaquette.OpticPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Compressed two-field history at arbitrary times, with the surviving operator placed at the center. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

def frame (H : Sq κ) (a b : ℝ) (X : Sq κ) := heat H a * X * heat H b
def stripe (H : Sq κ) (a t b : ℝ) (A B : Bool → Sq κ) := frame H a b (two A B (heat H t))
def stamp (G : Fabric κ I E) (i j : I) (t : ℝ) (q : Bool) :=
  if i = j then onSite G i t q else 0

variable [Fintype I] [DecidableEq E]
variable (g : ℝ) (i j : I) (q k : Bool) (t a b : ℝ)

omit [Fintype I] [DecidableEq E] in
theorem stamp_gate :
    G.gate i * stamp G i j t q = stamp G i j t q ∧
      stamp G i j t q * G.gate i = stamp G i j t q := by
  rw [stamp];split
  · exact onSite_low ..
  simp

theorem stamp_comm :
    Commute (heat (cut F g i) a) (stamp G i j t q) := by
  rw [stamp];split
  · have hc : Commute (heat (rest F g i) a) (onSite G i t q) :=
      (show Commute (heat (rest F g i) a) ((G.face i).op (Crown.ladder (!q))) from
        rest_comm F g i a _).smul_right _
    rw [split_heat]
    exact hc.mul_left ((site_live G i a t q).1.trans (site_live G i a t q).2.symm)
  exact Commute.zero_right _

theorem frame_gate (X : Sq κ) :
    G.gate i * frame (cut F g i) a b X * G.gate i =
      frame (cut F g i) a b (G.gate i * X * G.gate i) := by
  rw [frame,frame,← Matrix.mul_assoc,← Matrix.mul_assoc,← (cut_pass F g i a).eq,
    Matrix.mul_assoc _ (heat _ b),(cut_pass F g i b).eq]
  simp only [Matrix.mul_assoc]

theorem stamp_exact :
    G.gate i * (stripe (cut F g i) a t b (stem (G.site i) q k) (stem (G.site j) q k) -
      buffer (cut F g i) ((a+t+b)/2) (stamp G i j t q)) * G.gate i = 0 := by
  have he : G.gate i * two (stem (G.site i) q k) (stem (G.site j) q k)
      (heat (cut F g i) t) * G.gate i = heat (cut F g i) t * stamp G i j t q := by
    by_cases hh : i = j
    · subst j;rw [stamp,ite_eq_left rfl,stem_same]
    rw [stamp,ite_eq_right hh,mul_zero,stem_mixed F g i q k t hh]
  have hh (s : ℝ) : buffer (cut F g i) s (stamp G i j t q) =
      frame (cut F g i) s s (stamp G i j t q) := rfl
  rw [mul_sub,sub_mul,hh,stripe,frame_gate,frame_gate,he,(stamp_gate ..).1,(stamp_gate ..).2,
    frame,frame,← Matrix.mul_assoc,← heat_add,Matrix.mul_assoc,Matrix.mul_assoc,
    ← (stamp_comm F g i j q t b).eq,← (stamp_comm F g i j q t ((a+t+b)/2)).eq,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,← heat_add,add_halves,sub_self]

end Optic
end Mol
end Plaquette
