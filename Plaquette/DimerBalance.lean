module

public import Plaquette.DimerPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A volume-uniform form of (C3) with a product of entangled two-molecule vectors. -/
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

variable [NeZero n] [Nonempty κ] (F : A.net.Transfer)
  {g β : ℝ} (hd : (Fintype.card κ : ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
  (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β) (hc : 100000000 ≤ β*g^2)
include hd hg hi hb hc

theorem can_pay :
    A.target * Fintype.card (Grid n d) - A.value (F.avg g β) ≤
      0.000001 * Fintype.card (Grid n d) := by
  obtain ⟨ν,h,p,hz,hv⟩ := A.prepare
  have hs := F.trial_energy hd hg hi hb hc h p hz
  have he := A.net.spin_error h p
  rw [zero_pow two_ne_zero,mul_zero,mul_zero,abs_nonpos_iff,A.sum_spins,hv] at he
  have hu := A.net.spin_error (F.law g β) (F.cold hg.le hb (by linarith))
  rw [A.sum_spins] at hu
  have ht := A.net.edge_count
  have hq : 360 * (10000000*g)^2 ≤ 0.00000001 := by
    norm_num at hi
    nlinarith [mul_le_mul hi hi hg.le (by norm_num)]
  have hm : (Fintype.card (Index n d):ℝ) = Fintype.card (Grid n d) * (2:ℝ) := by
    simp [Index]
  rw [hm] at ht hs
  have hx := mul_le_mul_of_nonneg_left A.unit_range.1
    (show 0 ≤ 0.000001*(Fintype.card (Grid n d):ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) A.unit_range.1)
  linarith only [hx,he,hs,(abs_le.mp hu).2,ht,mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Link n d))),
    Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d))]

theorem balance :
    (0.831*A.cost0 (F.avg g β) + 0.381*A.cost1 (F.avg g β))/(8*0.62) +
     (0.831*0.62/8 + 0.000999) * Fintype.card (Grid n d) ≤
      ((A.price (F.avg g β)).a + (A.price (F.avg g β)).b)/2 := by
  have he := A.can_pay F hd hg hi hb hc
  have h := A.instant (F.law g β)
  rw [Stellar.balance] at h
  change 0 ≤ ((_ + _)/2 - 0.85 * (A.value (F.avg g β) - A.target * Fintype.card (Grid n d))
    - (0.831*A.cost0 (F.avg g β) + 0.381*A.cost1 (F.avg g β))/(8*0.62)
    - 0.831*0.62/8*Fintype.card (Grid n d)
    - 0.04*((A.price (F.avg g β)).a - (A.price (F.avg g β)).a)
    + 0.285*((A.price (F.avg g β)).z - (A.price (F.avg g β)).z)
    - 0.001*Fintype.card (Grid n d)) at h
  linarith only [he,h,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d))]


end ArrayData

end Dimer
end Mol
end Plaquette
