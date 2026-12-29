module

public import Plaquette.FabricWard
public import Plaquette.MolCellSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The local d-wave pair and its exact low-energy compression in any molecular array. -/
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

open Crown


def typed (i : I) (b : Bool) := (G.site i).atSite (Cellar.source b)
def clipped (i : I) (b : Bool) := G.gate i * G.typed i b * G.gate i

theorem typed_tr (i : I) : G.typed i false = (G.typed i true)ᵀ :=
  (G.site i).tr pairD

theorem clip_eq (i : I) (b : Bool) :
    G.clipped i b = m0 G.lvl • (G.face i).op (ladder b) := by
  change (G.site i).atSite (low G.lvl) * (G.site i).atSite (Cellar.source b) *
    (G.site i).atSite (low G.lvl) = _
  rw [← map_mul,← map_mul,pair_source,map_smul]
  rfl

theorem typed_bound (i : I) (b : Bool) : ‖G.typed i b‖ ≤ 1 := source_cost _ _

theorem clip_bound (i : I) (b : Bool) : ‖G.clipped i b‖ ≤ 1 := by
  have hp := short (G.gate_proj i)
  exact (product_le (product_le hp (G.typed_bound i b)) hp).trans (by norm_num)

theorem typed_comm {i j : I} (h : i ≠ j) (b : Bool) (A : Op Orb) :
    Commute (G.typed i b) ((G.site j).atSite A) := (G.outside h).left (source_even _) _

theorem face_comm {i j : I} (h : i ≠ j) (B : Sq Bool) (A : Op Orb) :
    Commute ((G.face i).op B) ((G.site j).atSite A) := (G.outside h).left (column_even _ _) _

theorem clip_comm {i j : I} (h : i ≠ j) (b : Bool) :
    Commute (G.clipped i b) (G.gate j) := by
  rw [G.clip_eq]
  exact (G.face_comm h _ _).smul_left _

variable {K : Sq κ} [Fintype I]

theorem clip_pair (h : Law (Gibbs.avg K)) (s : Commute K G.tally) {i j : I} (he : i ≠ j) :
    Gibbs.avg K (G.clipped i true * G.clipped j false) =
      2*m0 G.lvl^2 * Gibbs.avg K (G.east i * G.east j) := by
  have hh : Commute ((G.face j).op up) ((G.face i).op down) := G.face_comm he.symm _ _
  have ht := h.tr ((G.face i).op up * (G.face j).op down)
  rw [transpose_mul,← (G.face j).tr,← (G.face i).tr,up_tr,down_tr,hh.eq] at ht
  rw [G.clip_eq,G.clip_eq,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,G.east_product s,Stellar.xy,Stellar.lateral,map_add,ht]
  simp only [ladder,Bool.false_eq_true,ite_false,ite_true]
  ring

end Fabric
end Mol
end Plaquette
