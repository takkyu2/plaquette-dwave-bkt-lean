module

public import Plaquette.FabricEnergy
public import Plaquette.AuroraScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Charge the finite-temperature trial entropy against the dimension-dependent margin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

namespace Transfer
variable {G} (F : G.Transfer)

variable [Fintype I] [DecidableEq E] {μ : Sq κ →ₗ[ℝ] ℝ} {g β : ℝ}


open Crystal.Light.Aurora
variable {n d : ℕ}

theorem trial_loss [Nonempty κ] (hd : (Fintype.card κ : ℝ) ≤ Real.exp (14*Fintype.card I))
    (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β) (hl : 10^24 ≤ d) (hc : start n d ≤ β*g^2)
    (h : Law μ) (hm : G.Cold μ 0) (hz : μ G.initial = 0) :
    μ G.gain - F.avg g β G.gain ≤ ((260*loss n-0.000008)/2)*Fintype.card I := by
  have hx₀ := allowance hl hc
  have hlow := F.energy_lower (F.law g β) (F.cold hg.le hb (by linarith only [hot n d,hc])) hg.le hi
  have hu := energy_trial (F.total_sym g) (h.rotated G.rotation_skew g) hd β
  change β * F.avg g β (F.total g) ≤ _ at hu
  have ht := F.energy_upper h hm hz hg.le hi
  have he := mul_le_mul_of_nonneg_left G.edge_count (show 0 ≤ β*g^2 by positivity)
  have hx := mul_le_mul_of_nonneg_right hx₀ (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by positivity)
  norm_num at ht hlow
  linarith only [hu,mul_le_mul_of_nonneg_left hlow hb.le,mul_le_mul_of_nonneg_left ht hb.le,
    he,hx,show 0 ≤ β*g^2*(Fintype.card I:ℝ) by positivity,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end Transfer

end Fabric
end Mol
end Plaquette
