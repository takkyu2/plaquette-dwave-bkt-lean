module

public import Plaquette.CrystalCost
public import Plaquette.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directed complex weights as commuting real coefficients on an
auxiliary two-dimensional factor. No fermionic signs are discarded. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor

variable {ι : Type}

theorem dbl_scale (z : ℂ) (t : ℝ) (A : Sq ι) :
    dbl (z • liftR (t • A)) = t • dbl (z • liftR A) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [dbl] <;> ring

theorem dbl_real (t : ℝ) (A : Sq ι) : dbl (liftR (t • A)) = t • dbl (liftR A) := by
  simpa using dbl_scale 1 t A

theorem dbl_transpose (z : ℂ) (A : Sq ι) :
    dbl (z • liftR Aᵀ) = (dbl (star z • liftR A))ᵀ := by
  rw [dbl_star]
  congr 1
  ext i j
  simp

theorem even_scale (t : ℝ) (A : Sq ι) :
    symmPart (t • A) = t • symmPart A := by
  rw [symmPart,symmPart,transpose_smul,smul_add,smul_comm t,smul_comm t]

theorem even_sum {α : Type} (s : Finset α) (A : α → Sq ι) :
    symmPart (∑ i ∈ s, A i) = ∑ i ∈ s, symmPart (A i) := by
  simp only [symmPart,transpose_sum,smul_sum,sum_add_distrib]

def multiply (ι : Type) [DecidableEq ι] (z : ℂ) := dbl (z • (1 : CM ι))

variable [Fintype ι] [DecidableEq ι]

theorem multiply_left (z : ℂ) (A : Sq ι) :
    multiply ι z * dbl (liftR A) = dbl (z • liftR A) := by
  rw [multiply,← dbl_mul,Matrix.smul_mul,one_mul]

theorem central_mul (z : ℂ) (A : Sq ι) : Commute (multiply ι z) (dbl (liftR A)) := by
  rw [Commute,SemiconjBy,multiply_left,multiply,← dbl_mul,Matrix.mul_smul,mul_one]

theorem multiply_bound (z : ℂ) : Bound (multiply ι z) (2 * ‖z‖) := by
  simpa only [multiply,liftR_one,mul_one] using
    (Bound.one (J := ι)).dbl_norm zero_le_one z

namespace Square
open Net
set_option synthInstance.maxSize 4096

abbrev RealIndex (n r m : ℕ) := Sector (Modes n r m) none

def doubled (n r m : ℕ) := (Amplify.grand (Modes n r m)).trans (Amplify.twice _)

variable {n r m q : ℕ}

theorem doubled_op (A : Op (Modes n r m)) :
    (doubled n r m).op A = dbl (liftR (block none A)) := Amplify.twice_op _

theorem scalar_complex (n r m : ℕ) (z : ℂ) :
    Scalar (doubled n r m) (multiply _ z) (2 * ‖z‖) where
  bound := multiply_bound z
  nonneg := by positivity
  central := by intro A; rw [doubled_op]; exact central_mul z _

theorem forward (e : Bond n) (r m q : ℕ) (U d g lam μ : ℝ) (z : ℂ) :
    Across (doubled n r m) e
      (dbl (z • liftR (block none (transfer (model r m q U d g lam μ) e))))
      (halfBudget m q g lam * (2 * ‖z‖)) := by
  have h := (scalar_complex n r m z).transfer e q U d g lam μ
  rwa [doubled_op,multiply_left] at h

def twoWay (A : Sq ι) (z w : ℂ) :=
  symmPart (dbl (z • liftR A) + dbl (w • liftR Aᵀ))

theorem twoWay_bound (e : Bond n) (r m q : ℕ) (U d g lam μ : ℝ) {z w : ℂ}
    {b : ℝ} (hz : ‖z‖ ≤ b) (hw : ‖w‖ ≤ b) :
    Across (doubled n r m) e
      (twoWay (block none (transfer (model r m q U d g lam μ) e)) z w)
      (b / 32768 * available m q g lam) := by
  rw [twoWay,dbl_transpose]
  refine ((forward e r m q U d g lam μ z).add
    (forward e r m q U d g lam μ (star w)).tr).even.mono ?_
  rw [norm_star,available]
  have h := half_nonneg m q g lam
  nlinarith [mul_le_mul_of_nonneg_left hz h,mul_le_mul_of_nonneg_left hw h]

end Square
end Plaquette
