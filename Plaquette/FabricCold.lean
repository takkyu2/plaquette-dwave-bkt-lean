module

public import Plaquette.FabricFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! An excitation probability bound of order g squared at every molecule, in the coupled electronic Gibbs law. -/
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

variable [Fintype I] [DecidableEq E] [Nonempty κ] {g β : ℝ}

theorem charge_tail (hg : 0 ≤ g) (hb : 0 < β) (i : I) :
    β * Mol.gap * F.avg g β (G.exc i) ≤
      16*β*(7000*g)^2/Mol.gap + 65536*Real.exp (-(β*Mol.gap/2)) := by
  have hl := self_match G.lvl
  let M := G.site i
  have ha : ∑ j, (M.atSite (Mol.drop G.lvl j))ᵀ * M.atSite (Mol.drop G.lvl j) =
      M.atSite (high G.lvl) := by
    simp only [← M.tr,← map_mul,← map_sum,drop_all]
  have ht := Gibbs.leakage (F.total_sym g) hb.le (M.proj (high_proj _)) ha
    (D := G.localH i) (fun j => by
      change M.atSite (base G.lvl G.lvl.U G.lvl.d) * M.atSite (Mol.drop G.lvl j) = _
      rw [← map_mul,hl.drop_zero,map_zero]) (fun _ => F.incident_off g i _)
    (by change M.atSite (high G.lvl) * M.atSite (base G.lvl G.lvl.U G.lvl.d) = _;rw [← map_mul,hl.high_base])
    (F.incident_cost hg i) (by positivity) (by norm_num [Mol.gap]) (representation_gap hl M)
  have he : M.atSite (high G.lvl) = G.exc i := by rw [high,map_sub,map_one]; rfl
  rw [he,show (Fintype.card (Fock Orb) : ℝ) = 16384 by norm_num [Fock,Orb],
    show (4:ℝ)*16384 = 65536 by norm_num] at ht
  exact ht

theorem cold (hg : 0 ≤ g) (hb : 0 < β) (hc : 1 ≤ β*g^2) :
    G.Cold (F.avg g β) (10000000*g) := by
  intro i
  have ht := F.charge_tail hg hb i
  have he : Real.exp (-(β*Mol.gap/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Mol.gap; positivity))
  apply le_of_mul_le_mul_left _ (show 0 < β * Mol.gap by unfold Mol.gap; positivity)
  refine ht.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 65536))).trans ?_
  norm_num [Mol.gap]
  linarith only [hc]

end Transfer

end Fabric
end Mol
end Plaquette
