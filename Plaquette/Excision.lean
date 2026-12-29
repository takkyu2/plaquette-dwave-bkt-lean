module

public import Plaquette.Spectator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A window bracketed by two pieces of free evolution. Comparing
insertions with identical low corner costs no entropy of the rest of the crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable [Nonempty κ] (E : Rep κ) {r t d : ℝ} {X Y R H U V : Sq κ}

theorem buffer_norm (hr : 0 ≤ r) (hu : ‖U‖ ≤ 1) :
    ‖heat E.H r * U * heat E.H r - E.P*U*E.P‖ ≤ 2*Real.exp (-r*edgeGap) := by
  have he := single_decay E hr
  have hs := single_norm E hr
  have hp := short E.P_proj
  rw [show heat E.H r * U * heat E.H r - E.P*U*E.P =
      (heat E.H r - E.P)*U*heat E.H r + E.P*U*(heat E.H r - E.P) by
    rw [sub_mul,sub_mul,mul_sub]; abel]
  exact (plus_cap (product_le (product_le he hu) hs)
    (product_le (product_le hp hu) he)).trans_eq (by ring)

theorem buffer_pair (hr : 0 ≤ r) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (he : E.P*U*E.P = E.P*V*E.P) :
    ‖heat E.H r * U * heat E.H r - heat E.H r * V * heat E.H r‖ ≤
      4*Real.exp (-r*edgeGap) := by
  have hi := buffer_norm E hr hu
  rw [he] at hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ (E.P*V*E.P) _).trans
    ((add_le_add hi ((norm_sub_rev _ _).le.trans (buffer_norm E hr hv))).trans_eq (by ring))

variable (hc : ∀ A, Commute R (E.atSite A))

omit [Nonempty κ] in
include hc in
theorem buffer_cut (hm : Commute R U) (r t : ℝ) :
    heat (R+E.H) r * (heat R t * U) * heat (R+E.H) r =
      heat R (r+t+r) * (heat E.H r * U * heat E.H r) := by
  have hK : Commute R E.H := hc _
  have ck (s : ℝ) : Commute (heat E.H r) (heat R s) :=
    (((hK.symm.smul_left _).smul_right _).exp_left).exp_right
  have cu : Commute U (heat R r) := (hm.symm.smul_right _).exp_right
  rw [heat_shift hK,heat_add,heat_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (heat E.H r) (heat R t),(ck t).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (heat R r),cu.eq,Matrix.mul_assoc (heat R r),
    ← Matrix.mul_assoc (heat E.H r) (heat R r),(ck r).eq]
  simp only [Matrix.mul_assoc]

end Time

end Lattice
end Plaquette
