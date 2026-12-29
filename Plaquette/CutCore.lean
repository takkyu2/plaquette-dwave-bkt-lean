module

public import Plaquette.CutMolecule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Particle-hole reflection of the seven-site Hubbard cell, including both potential contrasts. -/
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


namespace Fold
open Surface
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Seven (slot)
variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

def land (b : Bool) (v : Orb ↪ ι) : Orb ↪ κ :=
  ⟨fun a => e (Surface.put b (v a)), by
    intro i j h; apply v.injective
    cases b <;> simpa [Surface.put] using e.injective h⟩

theorem core_left (v : Orb ↪ ι) (l : Levels) (p : ℝ) (σ : Bool) :
    Mirror.left e r (atCore v l p σ) = atCore (land e false v) l p σ := by
  simp only [structure_core,repel,band,countAt,map_add,map_sub,map_smul,map_sum,left_hub,
    left_corr,left_occ]
  rfl

theorem band_right (v : Orb ↪ ι) (hr : ∀ i j, r.val (v i) = r.val (v j))
    {i j : Fin 7} (hi : i ≠ j) :
    Mirror.right e r (band v i j) = -(band (land e true v) i j) := by
  rw [band,band,map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  have he : slot i b ≠ slot j b := fun h => hi (congrArg Prod.fst
    (show (i,b) = (j,b) from Seven.slot_injective h))
  rw [map_smul,right_corr e r (v.injective.ne he),hr (slot i b) (slot j b),r.sq,
    neg_one_smul,neg_one_smul,neg_one_smul]
  rfl

theorem count_right (v : Orb ↪ ι) (i : Fin 7) :
    Mirror.right e r (countAt v i) = (2:ℝ) • (1 : Op κ) - countAt (land e true v) i := by
  simp only [countAt,map_add,right_occ,two_smul,land,Surface.put,ite_true,Function.Embedding.coeFn_mk]
  abel

theorem repel_right (v : Orb ↪ ι) :
    Mirror.right e r (repel v) = repel (land e true v) := by
  simp only [repel,map_sum,map_smul,right_hub]
  rfl

theorem core_right (v : Orb ↪ ι) (hr : ∀ i j, r.val (v i) = r.val (v j))
    (l : Levels) (p : ℝ) (σ : Bool) :
    Mirror.right e r (atCore v l p σ) = atCore (land e true v) l (-p) σ := by
  simp only [structure_core,map_add,map_sub,map_smul,repel_right,count_right,
    band_right e r v hr (show (0:Fin 7) ≠ 4 by decide),
    band_right e r v hr (show (1:Fin 7) ≠ 4 by decide),
    band_right e r v hr (show (2:Fin 7) ≠ 5 by decide),
    band_right e r v hr (show (3:Fin 7) ≠ 5 by decide),
    band_right e r v hr (show (0:Fin 7) ≠ 6 by decide),
    band_right e r v hr (show (1:Fin 7) ≠ 6 by decide),
    band_right e r v hr (show (2:Fin 7) ≠ 6 by decide),
    band_right e r v hr (show (3:Fin 7) ≠ 6 by decide),
    band_right e r v hr (show (0:Fin 7) ≠ 1 by decide),
    band_right e r v hr (show (2:Fin 7) ≠ 3 by decide)]
  module

end Fold


end Dimer
end Mol
end Plaquette
