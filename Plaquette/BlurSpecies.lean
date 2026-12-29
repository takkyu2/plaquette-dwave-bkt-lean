module

public import Plaquette.BlurEast
public import Plaquette.BlurPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Comparison of the arithmetic mean and each molecular species at every Fourier mode. -/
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


namespace Solid
variable (S : Solid n)


open Crystal.Light

theorem response_squares {H : Op (Sites n d)} (β : ℝ) (σ : Option Bool) (w : Grid n d → ℝ) :
    Time.formOf (correlation H β σ) w =
      Time.state H β (Time.mix w (observable σ) * (Time.mix w (observable σ))ᵀ) := by
  rw [Time.mix,transpose_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_sum,
    map_smul,smul_eq_mul,Time.formOf,correlation]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w i)]

theorem species_form (hd : 0 < d) (g β : ℝ) (σ : Option Bool) (w : Grid n d → ℝ) :
    Time.formOf (correlation (S.physical d g) β none) w ≤
      Time.formOf (correlation (S.physical d g) β σ) w := by
  rcases σ with _|i
  · exact le_rfl
  have ht : Time.formOf (correlation (S.physical d g) β (some true)) w =
      Time.formOf (correlation (S.physical d g) β (some false)) w := by
    simp only [Time.formOf,S.same_species]
  have hh := convexity (Time.law (S.physical_sym hd g) β)
    (Time.mix w (fun x => dPlus x false)) (Time.mix w (fun x => dPlus x true))
  have he : Time.mix w (observable none) = (1/2:ℝ) •
      (Time.mix w (fun x => dPlus x false)+Time.mix w (fun x => dPlus x true)) := by
    simp only [Time.mix,observable,smul_add,Finset.smul_sum,sum_add_distrib,smul_comm (w _)]
  rw [response_squares,response_squares] at ht ⊢
  rw [he]
  have hf (j : Bool) : observable (n:=n) (d:=d) (some j) = fun x => dPlus x j := rfl
  simp only [hf] at ht ⊢
  cases i <;> linarith only [hh,ht]

theorem species_mass [NeZero n] (hd : 0 < d) (g β : ℝ) (σ : Option Bool) (k : ℕ) :
    Light.mass (Blur.low k) (spectral (correlation (S.physical d g) β none)) ≤
      Light.mass (Blur.low k) (spectral (Far.reset (correlation (S.physical d g) β σ))) := by
  refine le_trans ?_ (Blur.monotone (B:=correlation (S.physical d g) β σ) k ?_)
  · refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (S.species_form hd g β σ (Light.field t))
      (div_nonneg (Blur.low_nonneg k (speed_bound t.1)) (vol_pos n d).le)
  intro x y
  by_cases he : x = y
  · subst y
    exact sub_nonneg.mp (Far.raised (Time.law (S.physical_sym hd g) β) (observable_norm σ) x)
  rw [Far.reset,ite_eq_right he]

end Solid

end Dimer
end Mol
end Plaquette
