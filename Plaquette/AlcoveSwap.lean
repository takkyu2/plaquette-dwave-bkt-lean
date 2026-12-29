module

public import Plaquette.AlcoveLeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! A swap in the local ground space probes only the off-diagonal part of the perturbation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

variable {L : Sq ι}

theorem swap_identity (hL : Projection L) (ha : L*A=A) (ha' : A*L=A) (hw : Commute (L*W*L) A)
    (hb : Aᵀ*A=B) : Aᵀ*W*A = B*W*L := by
  have he := congrArg Matrix.transpose ha
  rw [transpose_mul,hL.symm.eq] at he
  calc
    _ = Aᵀ * (L*W*L) * A := by rw [← mul_assoc,← mul_assoc,he,mul_assoc _ L,ha]
    _ = B*W*L := by rw [mul_assoc,hw.eq,← mul_assoc,hb,← mul_assoc,← mul_assoc,
      show B*L = B by rw [← hb,mul_assoc,ha']]

theorem swap [Nonempty ι] (h : State ((-β) • H) P) (hβ : 0 ≤ β)
    (hq : Projection Q) (he : A*P = Q*A) (hm : mass ((-β) • H) Q ≤ Real.exp (-40) * mass ((-β) • H) P)
    (hb : Aᵀ*A = B) (hp : Projection B) (hl : Projection L)
    (hc : Commute (H-D-W) A) (hd : D*A=0) (hz : B*D=0)
    (hw : Bound W r) (hr : 0 ≤ r) (hi : Aᵀ*W*A=B*W*L) :
    let ω := mean ((-β) • H) P
    20 * ω B ≤ Real.exp (-20) + β*r*Real.sqrt (ω (1-L)) := by
  let ω := mean ((-β) • H) P
  have ha : ∀ x : ι → ℝ, x ⬝ᵥ ((A*Aᵀ) *ᵥ x) ≤ x ⬝ᵥ x :=
    dual_contraction (fun x => by rw [hb];exact hp.le x)
  have ht := passive h hq he ha hm (-20)
  rw [Gibbs.drop_identity H D W _ _ _ hd hc,hb,hz,zero_add,hi,
    show B*W-B*W*L = B*W*(1-L) by rw [mul_sub,mul_one],map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,← Real.exp_add,show - -20 + (-40:ℝ) = -20 by norm_num] at ht
  have hf := cross h hw hr B (1-L)
  rw [hp.square,hp.symm.eq,hl.compl.square] at hf
  have hu := (root_bound h hp).2.2
  have hg := (abs_le.mp (hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hr hu) (Real.sqrt_nonneg _)))).1
  linarith only [ht,mul_le_mul_of_nonneg_left hg hβ]

end Alcove
end Plaquette
