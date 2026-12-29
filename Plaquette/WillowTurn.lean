module

public import Plaquette.WillowBranch
public import Plaquette.BirchCurved
public import Plaquette.Twist
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reverse a boundary channel to transpose the tilted generator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A C D X : Sq κ} {T : ι → Sq κ} {r w : ι → ℝ} {e : ℝ}

open Birch

def Paired (T : ι → Sq κ) (r w : ι → ℝ) :=
  ∃ j : ι ≃ ι, (∀ i, T (j i) = (T i)ᵀ) ∧ (∀ i, r (j i) = r i) ∧ ∀ i, w (j i) = -w i

omit [Fintype κ] [DecidableEq κ] in
theorem tr (A : Sq κ) : (liftR A)ᵀ = liftR Aᵀ := rfl

omit [Fintype κ] in
theorem transpose (ha : A.IsSymm) (hp : Paired T r w) (z : ℂ) :
    (tilted A T r w z)ᵀ = tilted A T r w (-z) := by
  obtain ⟨j,hj,hr,hw⟩ := hp
  simp only [tilted,transpose_add,transpose_sum,transpose_smul,tr,← kroneckerMap_transpose,
    ha.eq,transpose_one]
  congr 1
  apply Fintype.sum_equiv j
  intro i
  simp only [hj,hr,hw,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg]

omit [Fintype κ] in
theorem symmetric (ha : A.IsSymm) (hp : Paired T r w) : (Cedar.lift A T r).IsSymm := by
  have hh := transpose ha hp 0
  rw [neg_zero,untilted,tr] at hh
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun hh i) j)

omit [Fintype κ] in
theorem hermitian (ha : A.IsSymm) (hp : Paired T r w) : Birch.Physical (tilted A T r w) := by
  intro t
  have ht := transpose ha hp (-((t:ℂ)*Complex.I))
  rw [neg_neg] at ht
  refine Eq.trans ?_ ht
  simp only [tilted,conjTranspose_add,conjTranspose_sum,conjTranspose_smul,star_trivial,
    Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,liftR_star,transpose_add,transpose_sum,transpose_smul,tr]

end Willow
end Plaquette
