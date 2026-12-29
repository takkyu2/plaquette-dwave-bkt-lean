module

public import Plaquette.Weave
public import Plaquette.MeanPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Linear combinations with a fixed absolute mass can use the same local estimates. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Surface
variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (w : X → ℝ) := ∑ i, |w i|

def mix (w : X → ℝ) (A : X → Sq κ) := ∑ i, w i • A i

def formOf (K : X → X → ℝ) (w : X → ℝ) := ∑ i, ∑ j, w i*w j*K i j

theorem combine_uniform {A B : X → X → ℝ} {ε : ℝ} (h : ∀ i j, |A i j - B i j| ≤ ε)
    (w : X → ℝ) : |formOf A w - formOf B w| ≤ mass w ^ 2 * ε := by
  have he : mass w ^ 2 * ε = ∑ i, ∑ j, |w i| * |w j| * ε := by
    rw [mass,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
  simp only [he,formOf,← sum_sub_distrib,← mul_sub]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

omit [Fintype κ] [DecidableEq κ] in
theorem mix_tr (w : X → ℝ) {A : X → Sq κ} (h : ∀ i, (A i)ᵀ = A i) :
    (mix w A)ᵀ = mix w A := by simp only [mix,transpose_sum,transpose_smul,h]

theorem mix_cap (w : X → ℝ) {A : X → Sq κ} {a : ℝ} (h : ∀ i, ‖A i‖ ≤ a) :
    ‖mix w A‖ ≤ mass w * a := by
  rw [mass,Finset.sum_mul,mix]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem mix_diff (w : X → ℝ) {A B : X → Sq κ} {a : ℝ} (h : ∀ i, ‖A i - B i‖ ≤ a) :
    ‖mix w A - mix w B‖ ≤ mass w * a := by
  simp only [mix,← sum_sub_distrib,← smul_sub]
  exact mix_cap w h

theorem two_sums (F : X → X → Y → Y → ℝ) :
    (∑ i, ∑ j, ∑ u, ∑ v, F i j u v) = ∑ u, ∑ v, ∑ i, ∑ j, F i j u v := by
  simpa only [Fintype.sum_prod_type] using (sum_comm (s := univ) (t := univ)
    (f := fun (a : X × X) (b : Y × Y) => F a.1 a.2 b.1 b.2))

theorem mix_pair (H : Sq κ) (β t : ℝ) (w : X → ℝ) (A : X → Sq κ) :
    pair H β t (mix w A) (mix w A) = formOf (fun i j => pair H β t (A i) (A j)) w := by
  simp only [mix,pair,formOf,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mix_time (H : Sq κ) (β : ℝ) (N : ℕ) (w : X → ℝ) (A : X → Sq κ) :
    timePair H β N (mix w A) (mix w A) =
      formOf (fun i j => timePair H β N (A i) (A j)) w := by
  simp only [timePair,timeMean,mix_pair,formOf,Finset.sum_div,Finset.mul_sum]
  rw [two_sums]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mass_square {M : ℕ} (h : 0 < M) (w : X → ℝ) :
    mass (squareWeight M w) = mass w := by
  rw [mass,mass,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [squareWeight,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
  field_simp


end Time

end Lattice
end Plaquette
