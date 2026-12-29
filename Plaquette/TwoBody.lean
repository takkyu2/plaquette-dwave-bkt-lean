module

public import Plaquette.LocalGap
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Tensor product of two finite real Hilbert spaces. A two-plaquette ket
is a matrix whose row and column index label left and right occupations.
The scalar product is the real Hilbert–Schmidt pairing. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Tensor

abbrev Sq (ι : Type) := Matrix ι ι ℝ
variable {ι : Type} [Fintype ι]

def br (X Y : Sq ι) := (Xᵀ * Y).trace

theorem br_entries (X Y : Sq ι) : br X Y = ∑ i, ∑ j, X i j * Y i j := by
  rw [br,trace,sum_comm]
  simp only [diag_apply,Matrix.mul_apply,transpose_apply]

theorem br_comm (X Y : Sq ι) : br X Y = br Y X := by
  rw [br,br,← trace_transpose (Xᵀ * Y),transpose_mul,transpose_transpose]

theorem br_swap (X Y : Sq ι) : br Xᵀ Yᵀ = br X Y := by
  simp only [br,transpose_transpose]
  rw [trace_mul_comm,← br,br_comm]
  rfl

theorem br_move (X Y : Sq ι) : br Xᵀ Y = br X Yᵀ := by
  rw [← br_swap X Yᵀ,transpose_transpose]

@[simp] theorem br_zero (X : Sq ι) : br 0 X = 0 := by simp [br]
@[simp] theorem zero_br (X : Sq ι) : br X 0 = 0 := by simp [br]

theorem br_add (X Y Z : Sq ι) : br (X+Y) Z = br X Z + br Y Z := by
  simp only [br,transpose_add,Matrix.add_mul,trace_add]

theorem add_br (X Y Z : Sq ι) : br X (Y+Z) = br X Y + br X Z := by
  simp only [br,Matrix.mul_add,trace_add]

theorem br_sub (X Y Z : Sq ι) : br (X-Y) Z = br X Z - br Y Z := by
  simp only [br,transpose_sub,Matrix.sub_mul,trace_sub]

theorem sub_br (X Y Z : Sq ι) : br X (Y-Z) = br X Y - br X Z := by
  simp only [br,Matrix.mul_sub,trace_sub]

theorem br_smul (a : ℝ) (X Y : Sq ι) : br (a • X) Y = a * br X Y := by
  simp only [br,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem smul_br (a : ℝ) (X Y : Sq ι) : br X (a • Y) = a * br X Y := by
  simp only [br,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem br_sum {α : Type} (s : Finset α) (X : α → Sq ι) (Y : Sq ι) :
    br (∑ a ∈ s, X a) Y = ∑ a ∈ s, br (X a) Y := by
  simp only [br,transpose_sum,Matrix.sum_mul,trace_sum]

theorem sum_br {α : Type} (X : Sq ι) (s : Finset α) (Y : α → Sq ι) :
    br X (∑ a ∈ s, Y a) = ∑ a ∈ s, br X (Y a) := by
  simp only [br,Matrix.mul_sum,trace_sum]

theorem br_tensor (x y z w : ι → ℝ) :
    br (vecMulVec x y) (vecMulVec z w) = (x ⬝ᵥ z) * (y ⬝ᵥ w) := by
  simp only [br_entries,vecMulVec_apply,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem br_rank (x y : ι → ℝ) (X : Sq ι) :
    br (vecMulVec x y) X = x ⬝ᵥ (X *ᵥ y) := by
  simp only [br_entries,vecMulVec_apply,mulVec,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem br_nonneg (X : Sq ι) : 0 ≤ br X X := by
  rw [br_entries]
  exact sum_nonneg fun i _ => sum_nonneg fun _ _ => mul_self_nonneg _

def act (A B X : Sq ι) := A * X * Bᵀ
def joint (A X : Sq ι) := A * X + X * Aᵀ

theorem act_rank (A B : Sq ι) (x y : ι → ℝ) :
    act A B (vecMulVec x y) = vecMulVec (A *ᵥ x) (B *ᵥ y) := by
  rw [act,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem act_adj (A B X Y : Sq ι) : br (act A B X) Y = br X (act Aᵀ Bᵀ Y) := by
  simp only [br,act,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

theorem act_comp (A B C D X : Sq ι) :
    act A B (act C D X) = act (A*C) (B*D) X := by
  simp only [act,transpose_mul,Matrix.mul_assoc]

theorem joint_adj {A : Sq ι} (h : A.IsSymm) (X Y : Sq ι) :
    br (joint A X) Y = br X (joint A Y) := by
  rw [joint,joint,br_add,add_br,br,br,br,br,transpose_mul,transpose_mul,
    transpose_transpose,h.eq,Matrix.mul_assoc A Xᵀ Y,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem joint_rank (A : Sq ι) (x y : ι → ℝ) :
    joint A (vecMulVec x y) =
      vecMulVec (A *ᵥ x) y + vecMulVec x (A *ᵥ y) := by
  rw [joint,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem joint_swap (A X : Sq ι) : joint A Xᵀ = (joint A X)ᵀ := by
  rw [joint,joint,transpose_add,transpose_mul,transpose_mul,transpose_transpose,add_comm]

theorem joint_add (A X Y : Sq ι) : joint A (X+Y) = joint A X + joint A Y := by
  rw [joint,joint,joint,Matrix.mul_add,Matrix.add_mul]
  abel

theorem joint_sub (A X Y : Sq ι) : joint A (X-Y) = joint A X - joint A Y := by
  rw [joint,joint,joint,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem joint_smul (A : Sq ι) (z : ℝ) (X : Sq ι) :
    joint A (z • X) = z • joint A X := by
  rw [joint,joint,Matrix.mul_smul,Matrix.smul_mul,smul_add]

theorem joint_sum {α : Type} (A : Sq ι) (s : Finset α) (X : α → Sq ι) :
    joint A (∑ i ∈ s, X i) = ∑ i ∈ s, joint A (X i) := by
  simp only [joint, Matrix.mul_sum,Matrix.sum_mul,sum_add_distrib]

end Tensor
end Plaquette
