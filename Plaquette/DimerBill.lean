module

public import Plaquette.DimerAdjust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Match rescaled time and the exact Gibbs measure to the variational lower bound. -/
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

namespace ArrayData
variable (A : ArrayData κ n d)


open Crystal.Light

variable (F : A.net.Transfer) {g β τ : ℝ}

theorem rescale (g β : ℝ) (ht : 0 < τ) :
    Time.state (τ • F.total g) (β/τ) = F.avg g β := by
  rw [Time.state,Fabric.Transfer.avg,smul_smul,neg_mul,div_mul_cancel₀ _ ht.ne']

theorem bill_value (g β : ℝ) (ht : 0 < τ) (t : Light.Mode n d) :
    bill (τ • F.total g) (β/τ) (τ*A.rate g) (A.adjust g) t =
      A.moment F g β (Light.field t) := by
  rw [bill,A.rescale F g β ht,double,lie_scale,lie_smul,map_smul,smul_eq_mul,
    mul_div_mul_left _ _ ht.ne',A.test_mix]
  rfl

theorem duration {N : ℕ} (ht : 0 < τ) (hb : floorTemp n d ≤ β*g^2)
    (hr : Time.Band.Fits (β/τ) N) : floorTemp n d ≤ 80*N*(τ*A.rate g) := by
  have hf := hr.thin
  rw [div_right_comm,div_le_iff₀ ht] at hf
  have hu := mul_le_mul_of_nonneg_left A.unit_range.1
    (show 0 ≤ 80*N*τ*g^2 by positivity)
  rw [rate]
  linarith only [hb,hu,mul_le_mul_of_nonneg_right hf (sq_nonneg g),
    floor_high n d]

variable [NeZero n] [Nonempty κ] (ht : 0 < τ) (hd : 10^24 ≤ d)
  (hκ : (Fintype.card κ:ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
  (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β) (hc : floorTemp n d ≤ β*g^2)
  (s : Commute (F.total g) A.net.tally)
include ht hd hκ hg hi hb hc s

theorem balance_window :
    (∑ t, pay t * bill (τ • F.total g) (β/τ) (τ*A.rate g) (A.adjust g) t)/(8*0.62) +
      (0.831*0.62/8 + 0.00099) * vol n d ≤
      Light.mass window (spectral (A.bare (F.avg g β))) := by
  have hs := (floor_high n d).trans hc
  have ha := A.balance F hκ hg hi hb (by linarith only [hs])
  have he := weighted_cost A F hg hi hb (by linarith only [hs]) s A.lower A.upper hd
  have hv := A.bare_window (s.smul_left (-β)) (F.law g β)
    (F.cold hg.le hb (by linarith only [hs]))
  have hu : (10000000*g)^2/16 ≤ 0.000001 := by
    norm_num at hi
    linarith only [mul_le_mul hi hi hg.le (by norm_num)]
  simp only [A.bill_value F g β ht]
  refine le_trans ?_ hv
  change _ ≤ ((A.price (F.avg g β)).a + (A.price (F.avg g β)).b)/2 -
    (10000000*g)^2/16*vol n d
  have ht' := mul_le_mul_of_nonneg_right hu (vol_pos n d).le
  rw [show (10:ℝ)^(-16:ℤ) = 1/10^16 by norm_num] at he
  rw [div_eq_mul_inv] at ha ⊢
  norm_num only [show ((8:ℝ)*0.62)⁻¹ = 25/124 by norm_num] at ha ⊢
  linarith only [ha,he,ht',vol_pos n d]

end ArrayData

end Dimer
end Mol
end Plaquette
