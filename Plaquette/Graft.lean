module

public import Plaquette.Excision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Replacing a block inside a product of full heat kernels. -/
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

def windowCost (d r t : ℝ) :=
  2*(Real.exp ((r+t+r)*d)-1) + 256*Real.exp ((r+t+r)*d)*(4*Real.exp (-r*edgeGap))

theorem window (hc : ∀ A, Commute R (E.atSite A))
    (hk : ‖H-(R+E.H)‖ ≤ d) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : Splice H d t 1 X (heat R t * U)) (hy : Splice H d t 1 Y (heat R t * V))
    (cu : Commute R U) (cv : Commute R V)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (he : E.P*U*E.P = E.P*V*E.P) :
    Estimate H (r+t+r) (windowCost d r t) (heat H r * X * heat H r - heat H r * Y * heat H r) := by
  have hf := Splice.flow H hr hk
  have hg := (Splice.flow H (add_nonneg (add_nonneg hr ht) hr) hk).bound
  rw [sub_sub_cancel] at hf
  rw [sub_sub_cancel,mul_one] at hg
  have ha := ((hf.times hx).times hf).error
  have hb := ((hf.times hy).times hf).error
  rw [buffer_cut E hc cu] at ha
  rw [buffer_cut E hc cv] at hb
  have hd := (spectator E hc hg).times (Estimate.insert H (buffer_pair E hr hu hv he))
  rw [add_zero,mul_sub] at hd
  have h := (ha.minus hb).plus hd
  have hz (A B C D : Sq κ) : A-B-(C-D)+(B-D)=A-C := by abel
  rw [hz] at h
  exact h.mono (by unfold windowCost; linarith)

omit [Nonempty κ] [Fintype κ] [DecidableEq κ] in
theorem window_price {g : ℝ} (hg : g ≤ 1/10^18) (ht : t ≤ 80) (ht₀ : 0 ≤ t) :
    windowCost (1120*g) 2048 t ≤ 1/10^10 := by
  have hm : (2048+t+2048)*(1120*g) ≤ 5/10^12 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ (2048+t+2048)*1120)]
  have hl : Real.exp (5/10^12) ≤ 1 + 1/10^11 := by
    rw [← inv_inv (Real.exp _),inv_le_iff_one_le_mul₀ (by positivity),← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-(5/10^12))]
  have hu : Real.exp (-2048*edgeGap) ≤ 1/2^52 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) he 52).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num [edgeGap]
  have ha := (Real.exp_le_exp.mpr hm).trans hl
  unfold windowCost
  linarith only [ha,mul_le_mul ha hu (Real.exp_pos _).le (by norm_num)]

end Time

end Lattice
end Plaquette
