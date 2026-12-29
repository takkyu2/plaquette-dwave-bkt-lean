module

public import Plaquette.OpticLeaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! After removing the incident hopping the second molecule can be arbitrary in a mixed insertion. -/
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

theorem onSite_low (G : Fabric κ I E) (i : I) (t : ℝ) (q : Bool) :
    G.gate i * onSite G i t q = onSite G i t q ∧
    onSite G i t q * G.gate i = onSite G i t q := by
  rw [← one_sprig G i q false t]
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(G.gate_proj i).idem]
  rw [Matrix.mul_assoc _ (G.gate i),(G.gate_proj i).idem]

theorem site_live (G : Fabric κ I E) (i : I) (s t : ℝ) (q : Bool) :
    heat (G.localH i) s * onSite G i t q = onSite G i t q ∧
    onSite G i t q * heat (G.localH i) s = onSite G i t q := by
  refine ⟨heat_kills ?_ s,?_⟩
  · rw [← (onSite_low G i t q).1,← Matrix.mul_assoc,gate_kill,zero_mul]
  have hc : onSite G i t q * G.localH i = 0 := by
    rw [← (onSite_low G i t q).2,Matrix.mul_assoc,Duo.highOne _ (self_match G.lvl),mul_zero]
  have he := heat_through (show SemiconjBy (onSite G i t q) (G.localH i) 0 by
    rw [SemiconjBy,hc,zero_mul]) s
  rwa [show heat (0:Sq κ) s = 1 by rw [heat,smul_zero,NormedSpace.exp_zero],one_mul] at he

variable [Fintype I] [DecidableEq E]
variable (g : ℝ) (i : I) (q k : Bool) (t : ℝ)

theorem stem_mixed {j : I} (hij : i ≠ j) :
    G.gate i * two (stem (G.site i) q k) (stem (G.site j) q k)
      (heat (cut F g i) t) * G.gate i = 0 := by
  have he (a b : Bool) :
      G.gate i * (stem (G.site i) q k a * heat (cut F g i) t * stem (G.site j) q k b) *
        G.gate i = 0 := by
    have hh : Commute (G.gate i) (stem (G.site j) q k b) :=
      (G.outside hij).left (Duo.low_pass _) _
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ (stem (G.site j) q k b),← hh.eq,
      ← Matrix.mul_assoc _ (G.gate i),Matrix.mul_assoc _ (heat _ t),
      (cut_pass F g i t).eq,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      stem_low,zero_mul,zero_mul]
  rw [two,mul_sub,sub_mul,he,he,sub_self]

theorem stem_same :
    G.gate i * two (stem (G.site i) q k) (stem (G.site i) q k)
      (heat (cut F g i) t) * G.gate i = heat (cut F g i) t * onSite G i t q := by
  have ha (b : Bool) : Commute (heat (rest F g i) t) (stem (G.site i) q k b) :=
    rest_comm F g i t _
  have hb : Commute (heat (rest F g i) t) (G.gate i) := rest_comm F g i t _
  have he (a b : Bool) :
      stem (G.site i) q k a * heat (cut F g i) t * stem (G.site i) q k b =
        heat (rest F g i) t * (stem (G.site i) q k a * heat (G.localH i) t * stem (G.site i) q k b) := by
    rw [split_heat,← Matrix.mul_assoc,← (ha _).eq,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (stem _ _ _ a)]
  rw [two,he,he,← mul_sub,← Matrix.mul_assoc,← hb.eq,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (G.gate i)]
  erw [one_sprig G i q k t,split_heat,Matrix.mul_assoc,(site_live ..).1]

end Optic
end Mol
end Plaquette
