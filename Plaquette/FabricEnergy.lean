module

public import Plaquette.FabricDelta
public import Plaquette.FabricCold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The full microscopic energy comparison at low temperatures. The trial state may be entangled within cells. -/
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

theorem energy_upper (h : Law μ) (hc : G.Cold μ 0) (hz : μ G.initial = 0)
    (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ)) :
    rotated μ G.rotation g (F.total g) ≤
      -(g^2 * μ G.gain) + Fintype.card E * 10^(-18:ℤ) * g^2 := by
  have ht := (h.bound _).trans (G.forward hg)
  have hv := G.second_bound h le_rfl hc
  rw [mul_zero,mul_zero,abs_nonpos_iff] at hv
  have hr := G.total_R h
  have hz' : ∑ i, μ (G.exc i) ≤ 0 := by
    simpa using (sum_le_sum (s := univ) fun i _ => hc i)
  have hm : μ G.remainder = 0 := abs_nonpos_iff.mp
    (hr.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz'))
  rw [map_sub,map_add,map_smul,reserve,map_add,map_smul,hm,hz,smul_zero,
    smul_eq_mul,eq_neg_of_add_eq_zero_left hv] at ht
  rw [F.total_eq,map_add,map_smul,smul_eq_mul,rotated_apply _ G.rotation_skew g (G.ham g)]
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp (F.trial_cost h hg hc)).2 hg
  have he := mul_le_mul_of_nonneg_right hi (show 0 ≤ (Fintype.card E:ℝ)*g^2 by positivity)
  norm_num at ht hd he ⊢
  linarith only [(abs_le.mp ht).2,hd,he,show 0 ≤ (Fintype.card E:ℝ)*g^2 by positivity]

theorem energy_lower (h : Law μ) (hc : G.Cold μ (10000000*g))
    (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ)) :
    -(g^2 * μ G.gain) - Fintype.card E * 10^(-18:ℤ) * g^2 ≤ μ (F.total g) := by
  have hs : (-G.rotation)ᵀ = -(-G.rotation) := by rw [transpose_neg,G.rotation_skew]
  have ht := (h.bound _).trans (G.backward hg)
  have he := G.reserve_nonneg (h.rotated hs g) hg hi
  rw [rotated_apply _ hs] at he
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at ht
  have hv := G.second_bound h (by positivity) hc
  rw [F.total_eq,map_add,map_smul,smul_eq_mul]
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp (F.true_cost h hg hc)).1 hg
  have hu := mul_le_mul_of_nonneg_right hi (show 0 ≤ (Fintype.card E:ℝ)*g^2 by positivity)
  norm_num at hd hu ⊢
  linarith only [he,(abs_le.mp ht).2,mul_le_mul_of_nonneg_left
    (abs_le.mp hv).1 (sq_nonneg g),hd,hu,show 0 ≤ (Fintype.card E:ℝ)*g^2 by positivity]

theorem trial_energy [Nonempty κ] (hd : (Fintype.card κ : ℝ) ≤ Real.exp (14*Fintype.card I))
    (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β) (hc : 100000000 ≤ β*g^2)
    (h : Law μ) (hm : G.Cold μ 0) (hz : μ G.initial = 0) :
    μ G.gain - F.avg g β G.gain ≤ 0.000001*Fintype.card I := by
  have hl := F.energy_lower (F.law g β) (F.cold hg.le hb (by linarith)) hg.le hi
  have hu := energy_trial (F.total_sym g) (h.rotated G.rotation_skew g) hd β
  change β * F.avg g β (F.total g) ≤ _ at hu
  have ht := F.energy_upper h hm hz hg.le hi
  have he := mul_le_mul_of_nonneg_left G.edge_count (show 0 ≤ β*g^2 by positivity)
  have hx := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by positivity)
  norm_num at ht hl
  linarith only [hu,mul_le_mul_of_nonneg_left hl hb.le,mul_le_mul_of_nonneg_left ht hb.le,
    he,hx,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end Transfer

end Fabric
end Mol
end Plaquette
