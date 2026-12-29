module

public import Plaquette.OpticWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Moving a single odd field across a very short time by locally removing all terms touching it. -/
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

variable [Nonempty κ]
theorem slip {H X D : Sq κ} {s : ℝ} (hc : Commute (H-D) X) (hx : ‖X‖ ≤ 2)
    (hd : ‖D‖ ≤ 10000) (hs : 0 ≤ s) (hu : s ≤ 1/10^120) :
    Estimate H s (1/10^110) (heat H s * X - X * heat H s) := by
  have hh : Commute (heat (H-D) s) X := (hc.smul_left _).exp_left
  have he := (Splice.flow H hs hd).error
  have hm := Estimate.insert H hx
  have ht := he.times hm
  have hv := hm.times he
  rw [add_zero,Matrix.sub_mul,hh.eq] at ht
  rw [zero_add,Matrix.mul_sub] at hv
  have h := ht.minus hv
  rw [sub_sub_sub_cancel_right] at h
  have hk : Real.exp (s*10000) ≤ 1 + 1/10^115 := by
    rw [← inv_inv (Real.exp _),inv_le_iff_one_le_mul₀ (by positivity),← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-(s*10000)),hu]
  exact h.mono (by linarith only [hk])

variable [Fintype I] [DecidableEq E] {g s : ℝ}

theorem stem_slip (hg : 0 ≤ g) (hi : g ≤ 1) (hs : 0 ≤ s) (hu : s ≤ 1/10^120)
    (i : I) (q k b : Bool) :
    Estimate (F.total g) s (1/10^110)
      (heat (F.total g) s * stem (G.site i) q k b - stem (G.site i) q k b * heat (F.total g) s) := by
  apply slip (D:=G.localH i+F.incident g i) _ (stem_cost ..) _ hs hu
  · rw [← sub_sub]
    exact F.incident_off _ _ _
  exact (plus_cap (local_width G i) (cut_cost F hg i)).trans (by linarith only [hi])

end Optic
end Mol
end Plaquette
