module

public import Plaquette.TwoBody
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reduced resolvent of the sum of two copies. All zero denominators
are projected out. The right inverse on a source is proved with an
explicit support condition, discharged later for every hopping source. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Tensor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι}

omit [Fintype ι] [DecidableEq ι] in
theorem herm (h : A.IsSymm) : A.IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,h.eq]

variable (h : A.IsSymm)

def Q : Sq ι := (herm h).eigenvectorUnitary
def level (i : ι) : ℝ := (herm h).eigenvalues i
def mode (i : ι) : ι → ℝ := (Q h).col i
def omega (i j : ι) := level h i + level h j

theorem unitL : (Q h)ᵀ * Q h = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (herm h).eigenvectorUnitary.property.1

theorem unitR : Q h * (Q h)ᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (herm h).eigenvectorUnitary.property.2

theorem mode_norm (i : ι) : mode h i ⬝ᵥ mode h i = 1 := by
  have e := congrFun (congrFun (unitL h) i) i
  simpa only [Matrix.mul_apply,transpose_apply,one_apply_eq,mode,dotProduct,col_apply] using e

theorem mode_eigen (i : ι) : A *ᵥ mode h i = level h i • mode h i := by
  have e : mode h i = ((herm h).eigenvectorBasis i).ofLp := by
    funext j
    exact (herm h).eigenvectorUnitary_apply j i
  rw [e]
  exact (herm h).mulVec_eigenvectorBasis i

def fourier (X : Sq ι) : Sq ι := act (Q h)ᵀ (Q h)ᵀ X
def inverse (X : Sq ι) : Sq ι := act (Q h) (Q h) X

theorem fourier_inverse (X : Sq ι) : fourier h (inverse h X) = X := by
  rw [fourier,inverse,act_comp,unitL,act,transpose_one,one_mul,mul_one]

theorem inverse_fourier (X : Sq ι) : inverse h (fourier h X) = X := by
  rw [inverse,fourier,act_comp,unitR,act,transpose_one,one_mul,mul_one]

theorem fourier_inj : Function.Injective (fourier h) :=
  Function.LeftInverse.injective (inverse_fourier h)

theorem fourier_apply (X : Sq ι) (i j : ι) :
    fourier h X i j = br (vecMulVec (mode h i) (mode h j)) X := by
  rw [fourier,act,transpose_transpose,Matrix.mul_assoc,br_rank]
  rfl

theorem fourier_joint (X : Sq ι) (i j : ι) :
    fourier h (joint A X) i j = omega h i j * fourier h X i j := by
  rw [fourier_apply,fourier_apply,← joint_adj h,joint_rank,mode_eigen,mode_eigen,
    smul_vecMulVec,vecMulVec_smul,br_add,br_smul,br_smul,omega,add_mul]

theorem parseval (X Y : Sq ι) :
    br X Y = ∑ i, ∑ j, fourier h X i j * fourier h Y i j := by
  rw [← br_entries,fourier,fourier,act_adj,transpose_transpose,act_comp,unitR,act,
    one_mul,transpose_one,mul_one]

def green (X : Sq ι) : Sq ι :=
  inverse h (Matrix.of fun i j => fourier h X i j / omega h i j)

def resol (X Y : Sq ι) : ℝ := br X (green h Y)

theorem fourier_green (X : Sq ι) (i j : ι) :
    fourier h (green h X) i j = fourier h X i j / omega h i j := by
  rw [green,fourier_inverse,Matrix.of_apply]

theorem resol_eq (X Y : Sq ι) :
    resol h X Y = ∑ i, ∑ j, (fourier h X i j * fourier h Y i j) / omega h i j := by
  rw [resol,parseval h]
  simp only [fourier_green,mul_div_assoc]

theorem resol_swap (X Y : Sq ι) : resol h X Y = resol h Y X := by
  rw [resol_eq,resol_eq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

theorem resol_flip (X Y : Sq ι) : resol h Xᵀ Yᵀ = resol h X Y := by
  rw [resol_eq,resol_eq,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [fourier_apply,← br_move,transpose_vecMulVec,omega,add_comm]

theorem resol_add (X Y Z : Sq ι) : resol h (X+Y) Z = resol h X Z + resol h Y Z :=
  br_add ..

theorem resol_sub (X Y Z : Sq ι) : resol h (X-Y) Z = resol h X Z - resol h Y Z :=
  br_sub ..

theorem resol_smul (c : ℝ) (X Y : Sq ι) : resol h (c • X) Y = c * resol h X Y :=
  br_smul ..

theorem add_resol (X Y Z : Sq ι) : resol h X (Y+Z) = resol h X Y + resol h X Z := by
  rw [resol_swap,resol_add,resol_swap h Y X,resol_swap h Z X]

theorem sub_resol (X Y Z : Sq ι) : resol h X (Y-Z) = resol h X Y - resol h X Z := by
  rw [resol_swap,resol_sub,resol_swap h Y X,resol_swap h Z X]

theorem smul_resol (c : ℝ) (X Y : Sq ι) : resol h X (c • Y) = c * resol h X Y := by
  rw [resol_swap,resol_smul,resol_swap]

/-- No component at total excitation below c. -/
def Above (X : Sq ι) (c : ℝ) : Prop :=
  ∀ i j, omega h i j < c → fourier h X i j = 0

variable {h} {X Y : Sq ι} {c : ℝ}

theorem Above.weaken {d : ℝ} (a : Above h X c) (e : d ≤ c) : Above h X d :=
  fun i j z => a i j (z.trans_le e)

theorem Above.add (a : Above h X c) (b : Above h Y c) : Above h (X+Y) c := by
  intro i j e
  rw [fourier_apply,add_br,← fourier_apply,← fourier_apply,a i j e,b i j e,add_zero]

theorem Above.transpose (a : Above h X c) : Above h Xᵀ c := by
  intro i j e
  have w : omega h j i = omega h i j := add_comm _ _
  rw [fourier_apply,← br_move,transpose_vecMulVec,← fourier_apply,a _ _ (w.symm ▸ e)]

theorem Above.smul (a : Above h X c) (z : ℝ) : Above h (z • X) c := by
  intro i j e
  rw [fourier_apply,smul_br,← fourier_apply,a _ _ e,mul_zero]

theorem Above.solve (a : Above h X c) (hc : 0 < c) : joint A (green h X) = X := by
  apply fourier_inj h
  ext i j
  rw [fourier_joint,fourier_green]
  by_cases h0 : omega h i j = 0
  · rw [a i j (h0 ▸ hc),zero_div,mul_zero]
  · exact mul_div_cancel₀ _ h0

theorem Above.bound (a : Above h X c) (hc : 0 < c) :
    c * resol h X X ≤ br X X := by
  rw [resol_eq,parseval h,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases e : omega h i j < c
  · simp only [a i j e,zero_div,mul_zero,le_refl]
  · have h' := le_of_not_gt e
    rw [← mul_div_assoc,div_le_iff₀ (hc.trans_le h'),mul_comm c]
    exact mul_le_mul_of_nonneg_left h' (mul_self_nonneg _)

theorem resol_nonneg (ha : ∀ i, 0 ≤ level h i) (X : Sq ι) : 0 ≤ resol h X X := by
  rw [resol_eq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (mul_self_nonneg _) (add_nonneg (ha i) (ha j))

theorem variational (ha : ∀ i, 0 ≤ level h i)
    (a : Above h X c) (hc : 0 < c) (Y : Sq ι) :
    2 * br Y X - br Y (joint A Y) ≤ resol h X X := by
  rw [parseval h,parseval h Y (joint A Y),resol_eq,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [fourier_joint]
  have ho : 0 ≤ omega h i j := add_nonneg (ha i) (ha j)
  rcases ho.eq_or_lt with w|w
  · simp [← w,a i j (by rw [← w]; exact hc)]
  · rw [le_div_iff₀ w]
    linarith [sq_nonneg (fourier h X i j - omega h i j * fourier h Y i j)]

end Tensor
end Plaquette
