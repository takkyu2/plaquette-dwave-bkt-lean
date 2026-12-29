module

public import Plaquette.OpticBud
public import Plaquette.FabricPole
public import Plaquette.FabricFull
public import Plaquette.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Isolate the physical molecule, retaining the true heat flow as the reference. -/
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

theorem drop_short (l : Levels) (M : Rep κ) (j : Fock Orb) :
    ‖M.atSite (Mol.drop l j)‖ ≤ 1 := by
  have hp : Projection (Matrix.single j j (1:ℝ)) :=
    ⟨transpose_single _ _ _,by rw [Matrix.single_mul_single_same,one_mul]⟩
  have he := gram_norm (M.atSite (Mol.drop l j))
  rw [← M.tr,← map_mul,drop_sq,map_mul,map_mul] at he
  have hh := short (M.proj (high_proj l))
  nlinarith only [he,product_le (product_le hh (short (M.proj hp))) hh]

theorem hop_cost (e : E) : ‖F.hop e‖ ≤ 100 := by
  have hh := plus_cap (F.small e) (G.T_norm e)
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num)

theorem cut_cost {g : ℝ} (hg : 0 ≤ g) (i : I) : ‖F.incident g i‖ ≤ 7000*g := by
  rw [Fabric.Transfer.incident,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
  have hh := (norm_sum_le _ _).trans (sum_le_sum (s := G.starAt i) (fun e _ => hop_cost F e))
  rw [sum_const,nsmul_eq_mul] at hh
  have he : ((G.starAt i).card:ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  exact (mul_le_mul_of_nonneg_left hh hg).trans (by linarith only [mul_le_mul_of_nonneg_left he hg])

variable [Fintype I] [DecidableEq E]

def rest (g : ℝ) (i : I) := F.total g - G.localH i - F.incident g i
def cut (g : ℝ) (i : I) := F.total g - F.incident g i

theorem rest_pass (g : ℝ) (i : I) (A : Op Orb) :
    Commute (rest F g i) ((G.site i).atSite A) := F.incident_off g i A

theorem rest_comm (g : ℝ) (i : I) (t : ℝ) (A : Op Orb) :
    Commute (heat (rest F g i) t) ((G.site i).atSite A) :=
  ((rest_pass F g i A).smul_left (-t)).exp_left

theorem split_heat (g : ℝ) (i : I) (t : ℝ) :
    heat (cut F g i) t = heat (rest F g i) t * heat (G.localH i) t := by
  rw [show cut F g i = rest F g i + G.localH i by unfold rest cut;abel,
    heat_shift (show Commute (rest F g i) (G.localH i) from rest_pass F g i _)]

omit [Fintype I] [DecidableEq E] in
theorem gate_kill (G : Fabric κ I E) (i : I) : G.localH i * G.gate i = 0 := by
  rw [Fabric.localH,Fabric.gate,Duo.oneH,Duo.oneP,← map_mul,Duo.base_low (self_match _),map_zero]

theorem cut_pass (g : ℝ) (i : I) (t : ℝ) :
    Commute (heat (cut F g i) t) (G.gate i) := by
  rw [split_heat]
  have hc : Commute (G.localH i) (G.gate i) :=
    (gate_kill G i).trans (Duo.highOne _ (self_match G.lvl)).symm
  exact (show Commute (heat (rest F g i) t) (G.gate i) from rest_comm F g i t _).mul_left
    ((hc.smul_left _).exp_left)

end Optic
end Mol
end Plaquette
