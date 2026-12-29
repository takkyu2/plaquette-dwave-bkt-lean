module

public import Plaquette.FarGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A uniform atom at zero momentum gives an energy floor for all finite affine combinations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {X J : Type} [Fintype J] {G : Grid n d → Grid n d → ℝ}

def energy (K : X → X → ℝ) (x : J → X) (w : J → ℝ) := formOf (fun i j => K (x i) (x j)) w

def mean (n d : ℕ) : Profile n d := fun _ => (Fintype.card (Grid n d) : ℝ)⁻¹

theorem unit (n d : ℕ) : ∑ x, mean n d x = 1 := by
  simp only [mean,sum_const,nsmul_eq_mul,card_univ]
  exact mul_inv_cancel₀ (by positivity)

theorem expansion [Fintype X] [DecidableEq X] (f : X → ℝ) :
    (∑ x, f x • atomAt x) = f := by
  funext i
  simp [Finset.sum_apply,atomAt,mul_ite]

theorem average (hr : Reflections (formOf G)) {w : J → ℝ} (hw : ∑ i, w i = 1)
    (x : J → Grid n d) :
    cov (formOf G) (∑ i, w i • atomAt (x i)) (mean n d) =
      cov (formOf G) (atomAt 0) (mean n d) := by
  rw [hr.sum]
  have he (i : J) : cov (formOf G) (atomAt (x i)) (mean n d) =
      cov (formOf G) (atomAt 0) (mean n d) := same_mean hr _ _ _
  simp only [hr.scale,he,← Finset.sum_mul,hw,one_mul]

theorem reference (hr : Reflections (formOf G)) :
    formOf G (mean n d) = cov (formOf G) (atomAt 0) (mean n d) := by
  have he := average hr (unit n d) id
  simp only [id_eq,expansion,hr.self] at he
  exact he

theorem affine_min (hg : Gram G) (hr : Reflections (formOf G)) {w : J → ℝ}
    (hw : ∑ i, w i = 1) (x : J → Grid n d) :
    formOf G (mean n d) ≤ energy G x w := by
  let u := ∑ i, w i • atomAt (x i)
  have hh := hg.pos (u - mean n d)
  rw [hr.minus,show cov (formOf G) u (mean n d) = formOf G (mean n d) from
    (average hr hw x).trans (reference hr).symm] at hh
  have he : formOf G u = energy G x w := by
    unfold u
    rw [hr.all,energy,formOf]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hr.scale,hr.symm,hr.scale,hr.symm,hg.entry,mul_assoc]
  linarith only [he,hh]

end Far
end Crystal
end Plaquette
