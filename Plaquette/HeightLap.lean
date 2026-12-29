module

public import Plaquette.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The square lattice Laplacian with both orientations of the elementary difference. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}
abbrev Face (n : ℕ) := Site n → ℝ
abbrev Op (n : ℕ) := Sq (Site n)

def shift (n : ℕ) (z : Site n) : Op n :=
  Matrix.of fun x y => if x + z = y then 1 else 0

def along (n : ℕ) (i : Bool) := shift n (step i) - 1
def lap (n : ℕ) : Op n := ∑ i, (along n i)ᵀ * along n i

theorem shift_at (z : Site n) (f : Face n) (x : Site n) :
    (shift n z *ᵥ f) x = f (x + z) := by
  simp [shift,mulVec,dotProduct]

theorem shift_back (z : Site n) : (shift n z)ᵀ = shift n (-z) := by
  ext x y
  simp only [shift,transpose_apply,Matrix.of_apply,← sub_eq_add_neg,sub_eq_iff_eq_add]
  simp only [eq_comm (a:=y+z)]

theorem shift_mul (z w : Site n) : shift n z * shift n w = shift n (z+w) := by
  ext x y
  simp only [Matrix.mul_apply,shift,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,ite_true,add_assoc]

theorem along_at (i : Bool) (f : Face n) (x : Site n) :
    (along n i *ᵥ f) x = f (x+step i) - f x := by
  rw [along,sub_mulVec,one_mulVec,Pi.sub_apply,shift_at]

theorem back_at (i : Bool) (f : Face n) (x : Site n) :
    ((along n i)ᵀ *ᵥ f) x = f (x-step i) - f x := by
  rw [along,transpose_sub,transpose_one,shift_back,sub_mulVec,one_mulVec,Pi.sub_apply,shift_at,
    sub_eq_add_neg x]

theorem lap_symm (n : ℕ) : (lap n).IsSymm := by
  simp [Matrix.IsSymm,lap]

theorem lap_at (f : Face n) (x : Site n) :
    (lap n *ᵥ f) x = ∑ i, (2*f x - f (x+step i) - f (x-step i)) := by
  rw [lap,sum_mulVec,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,back_at,along_at,along_at,sub_add_cancel]
  ring

theorem gram_mv {α : Type} [Fintype α] (D : Sq α) (f : α → ℝ) :
    f ⬝ᵥ ((Dᵀ*D) *ᵥ f) = (D *ᵥ f) ⬝ᵥ (D *ᵥ f) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem dirichlet (f : Face n) :
    f ⬝ᵥ (lap n *ᵥ f) = ∑ i, (along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ f) := by
  simp only [lap,sum_mulVec,dotProduct_sum,gram_mv]

theorem size_pos (f : Face n) : 0 ≤ f ⬝ᵥ f :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem size_eq (f : Face n) : f ⬝ᵥ f = ∑ x, f x ^ 2 := by simp only [dotProduct,sq]

theorem diff_le (i : Bool) (f : Face n) :
    (along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ f) ≤ f ⬝ᵥ (lap n *ᵥ f) := by
  rw [dirichlet]
  exact single_le_sum (f:=fun j => (along n j *ᵥ f) ⬝ᵥ (along n j *ᵥ f))
    (fun j _ => size_pos (along n j *ᵥ f)) (mem_univ i)

theorem diff_bound (i : Bool) (f : Face n) :
    (along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ f) ≤ 4*(f ⬝ᵥ f) := by
  have he := Equiv.sum_comp (Equiv.addRight (step (n:=n) i)) (fun x => f x ^ 2)
  rw [size_eq,size_eq]
  refine (sum_le_sum (g:=fun x => 2*f (x+step i)^2 + 2*f x^2)
    fun x _ => ?_).trans_eq ?_
  · rw [along_at]; linarith [sq_nonneg (f (x+step i)+f x)]
  · change ∑ x, f (x+step i)^2 = _ at he
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he]
    ring

theorem level_band (i : Site n) : level (lap_symm n) i ∈ Set.Icc (0:ℝ) 8 := by
  let f := mode (lap_symm n) i
  have hn : f ⬝ᵥ f = 1 := mode_norm _ _
  have he : f ⬝ᵥ (lap n *ᵥ f) = level (lap_symm n) i := by
    have h : lap n *ᵥ f = level (lap_symm n) i • f := mode_eigen _ i
    rw [h,dotProduct_smul,smul_eq_mul,hn,mul_one]
  rw [← he,dirichlet]
  refine ⟨sum_nonneg fun j _ => size_pos (along n j *ᵥ f),?_⟩
  exact (sum_le_sum fun j _ => diff_bound j f).trans (by simp [hn]; norm_num)

end Height
end Plaquette
