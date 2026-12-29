module

public import Plaquette.GleamPort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Identify the molecular seam insertion as the change of the directed hopping. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.LightGauge
open Crystal Tensor Matrix NormedSpace
open scoped Plaquette.Seven
open Gleam (ramp)
open Crystal.Flow (length)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
variable {n d : ℕ} {g β ξ ζ : ℝ}

variable (S : Solid n)
def links (S : Solid n) (d : ℕ) (g : ℝ) (i : Fin n) (x : Grid n d) := forward i x g S.ξ S.ζ

theorem all_links (g : ℝ) (d : ℕ) :
    Gleam.untwisted (interior S d g) (links S d g) = -S.physical d g := by
  rw [Solid.physical,Dimer.h,Fintype.sum_sum_type,smul_add,← add_assoc,neg_add,Gleam.untwisted,interior]
  congr 1
  simp only [Fintype.sum_prod_type,Finset.smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  simpa only [links,Finset.smul_sum,neg_neg,← sum_neg_distrib] using
    (congrArg Neg.neg (forward_hop i x g S.ξ S.ζ S.r)).symm

theorem pulse {ι : Type} (J : Tensor.Sq ι) (t : ℝ) :
    insertion J t = Gleam.pair J (1/2) t - liftR (J + Jᵀ) := by
  rw [insertion,Gleam.pair,liftR_add,sub_smul,sub_smul,one_smul,one_smul]
  abel

theorem single (i : Fin n) (b : Cycle d) (x : Grid n d) (g t : ℝ) :
    insertion (if x i+1 = b then links S d g i x else 0) t =
      Gleam.pair (links S d g i x) (thread i b i x) t -
        liftR (links S d g i x + (links S d g i x)ᵀ) := by
  rw [pulse,thread]
  by_cases h : x i+1 = b
  · simp [h]
  have hz : liftR (0 : Op (Sites n d)) = 0 := by ext; simp
  simp [h,Gleam.pair,Mirror.phase_zero,liftR_add,hz]

theorem delta (i : Fin n) (b : Cycle d) (g t : ℝ) :
    insertion (arrival i b g S.ξ S.ζ) t =
      (∑ x, Gleam.pair (links S d g i x) (thread i b i x) t) -
        liftR ((∑ x, links S d g i x) + (∑ x, links S d g i x)ᵀ) := by
  rw [arrival,transpose_sum,← sum_add_distrib,liftR_sum,← sum_sub_distrib]
  simp only [← single]
  simp only [insertion,transpose_sum,liftR_sum,Finset.smul_sum,sum_add_distrib,links]

theorem molecular_phase (i : Fin n) (b : Cycle d) (g t : ℝ) :
    twisted (S.physical d g) i b g S.ξ S.ζ t =
      -Gleam.driven (interior S d g) (links S d g) i b t := by
  have he := (Gleam.all_terms (interior S d g) (links S d g) i).trans (all_links S g d)
  have hc := congrArg liftR he
  rw [Gleam.total,liftR_add,Crystal.liftR_neg] at hc
  rw [twisted,delta,Gleam.split,neg_add,eq_sub_of_add_eq hc]
  abel

end Mol.Dimer.LightGauge
end Plaquette
