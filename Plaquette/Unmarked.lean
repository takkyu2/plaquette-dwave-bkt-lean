module

public import Plaquette.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The entry with no tags is exactly the unnormalized full partition function. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


def timesLeft (A : Sq κ) : Sq κ →L[ℝ] Sq κ := (LinearMap.mulLeft ℝ A).toContinuousLinearMap

theorem left_flow (A X : Sq κ) : integrate (timesLeft A) X = exp A * X := by
  have hf : HasDerivAt (fun r : ℝ => 1 + r • A) A 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add (1:Sq κ))
  have hx := (product_limit hf (by simp)).mul_const X
  have he (r : ℝ) (n : ℕ) : (1 + r • A)^n * X = (approx (timesLeft A) 0 r ^ n) X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_assoc,ih]
      simp only [add_mul,one_mul,Matrix.smul_mul]
      simp [approx,timesLeft]
      rfl
  exact tendsto_nhds_unique
    (step_limit (timesLeft A) 0 (x := fun _ => X) tendsto_const_nhds)
    (hx.congr' (Filter.Eventually.of_forall fun n => he _ _))

def pick (s : Fock ι) : Table κ ι →ₗ[ℝ] Sq κ := LinearMap.proj s

theorem free_flow (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (X : Table κ ι)
    (s : Fock ι) (h : ∀ i ∈ s, F i = 0) :
    integrate (driving H o F) X s = exp H * X s := by
  have he (Y : Table κ ι) : pick s (driving H o F Y) = timesLeft H (pick s Y) := by
    change driving H o F Y s = H * Y s
    rw [drive,sum_eq_zero (fun i hi => by rw [h i hi,zero_mul,smul_zero]),add_zero]
  exact (exp_range _ _ (pick s) (LinearMap.continuous_of_finiteDimensional _) he X).trans
    (left_flow H (X s))

def bareProduct (H : α → Sq κ) : List α → Sq κ
  | [] => 1
  | u :: l => exp (H u) * bareProduct H l

theorem jets_none (H : α → Sq κ) (o : ι → ℕ) (F : ι → α → Sq κ) (l : List α) :
    jets H o F l ∅ = bareProduct H l := by
  induction l with
  | nil => simp [jets,bareProduct,origin]
  | cons u l ih =>
    rw [jets,free_flow _ _ _ _ _ (by simp),bareProduct,ih]

theorem blank_eq (H : α → Sq κ) (l : List α) :
    Slice.blank H l = (bareProduct H l).trace := by rw [Slice.blank,jets_none]

end Surface
end Plaquette
