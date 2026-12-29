module

public import Plaquette.TideChange
public import Plaquette.BinProfiles
public import Plaquette.OpticBinTimes
import Mathlib.Tactic.Ring

/-! Reconstruction of the two-bin kernel in every bilinear test. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def blip (u : Fin N) (i : Fin m) (A : Sq κ) : Tick N m → Sq κ :=
  fun z => if z = some (u,i) then A else 0

def single (u : Fin N) (i j : Fin m) (A : Bool → Sq κ) :=
  Tide.duo (blip u i (A false)) (blip u j (A true))

omit [Fintype κ] [DecidableEq κ] in
theorem expand (u : Fin N) (w : Fin m → ℝ) (A : Bool → Sq κ) (b : Bool) :
    tag u w A b = ∑ i, w i • blip u i (A b) := by
  funext z
  cases z with
  | none => simp [tag,Bins.mark,Finset.sum_apply,blip]
  | some s =>
    rcases s with ⟨v,k⟩
    by_cases h : v = u
    · subst v
      simp [tag,Bins.mark,Finset.sum_apply,blip,smul_ite]
    simp [tag,Bins.mark,Finset.sum_apply,blip,h]

variable {y : Duo κ (Tick N m) → Sq κ}
omit [Fintype κ] [DecidableEq κ] in
theorem grid (hy : Tide.Test y) (u : Fin N) (w : Fin m → ℝ) (A : Bool → Sq κ) :
    y (tag u w A) = ∑ i, ∑ j, (w i * w j) • y (single u i j A) := by
  have he : tag u w A = Tide.duo (tag u w A false) (tag u w A true) := by
    funext b; cases b <;> rfl
  conv => lhs; rw [he,expand,expand,hy.left]
  simp only [hy.right,Finset.smul_sum,smul_smul,single]

def mass (l : Levels) (δ : ℝ) (i j : Fin m) := kernel l m δ i j / (8*total l m δ)

omit [Fintype κ] [DecidableEq κ] in
theorem from_modes (hy : Tide.Test y) (l : Levels) (δ : ℝ) (u : Fin N) (A : Bool → Sq κ)
    (v : Fin m → Fin m) :
    ∑ a : Fin m, mult l δ a • y (tag u (vec l δ a ∘ v) A) =
      ∑ i, ∑ j, mass l δ (v i) (v j) • y (single u i j A) := by
  simp only [grid hy,Function.comp_apply,Finset.smul_sum,smul_smul,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul,mult_sum,mass]

theorem mass_rev (l : Levels) (δ : ℝ) (i j : Fin m) :
    mass l δ i.rev j.rev = mass l δ i j := by
  simp [mass,kernel,lower,rev_sep,add_comm]

end Mol.Dimer.Fold.Frost
end Plaquette
