module

public import Plaquette.LocalPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two-doublet corner, its matrix units and the order estimate
for the energy of a bond across cells. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {L R : Rep κ} (h : Apart L R)
include h

theorem axes_tr (i j : Labels) : (axes L R i j)ᵀ = axes L R j i := by
  rw [axes,axes,transpose_mul,← L.tr,← R.tr,unit_tr,unit_tr,(h.left (unit_even _ _) _).symm.eq]

theorem axes_mul (i j k : Labels) : axes L R i j * axes L R j k = axes L R i k := by
  rw [axes,axes,Matrix.mul_assoc,← Matrix.mul_assoc (R.atSite _),
    (h.left (unit_even _ _) _).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),
    ← map_mul,unit_mul,ite_eq_left rfl,← Matrix.mul_assoc,← map_mul,unit_mul,ite_eq_left rfl]
  rfl

theorem axes_form (x : κ → ℝ) (i j k : Labels) :
    x ⬝ᵥ (axes L R i j *ᵥ x) =
      (axes L R k i *ᵥ x) ⬝ᵥ (axes L R k j *ᵥ x) := by
  rw [← axes_mul h i k j,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,axes_tr h]

def readPair (L R : Rep κ) (x : κ → ℝ) (r : κ) (i : Labels) :=
  (axes L R (false,false) i *ᵥ x) r

theorem pair_form (A : Sq Labels) (x : κ → ℝ) :
    x ⬝ᵥ (fromPair L R A *ᵥ x) = ∑ r, gainPoly A (readPair L R x r) := by
  simp only [fromPair,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    axes_form h x _ _ (false,false)]
  simp only [dotProduct,Finset.mul_sum,gainPoly,readPair]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  simp only [mul_assoc]

theorem bed_form (x : κ → ℝ) :
    x ⬝ᵥ (bed L R *ᵥ x) = ∑ r, readPair L R x r ⬝ᵥ readPair L R x r := by
  rw [bed_eq]
  simp only [sum_mulVec,dotProduct_sum,axes_form h x _ _ (false,false)]
  simp only [dotProduct,readPair]
  rw [sum_comm]

theorem reward_cap {p q : Bool} (he : p ≠ q) (x : κ → ℝ) :
    x ⬝ᵥ (reward L R p q *ᵥ x) ≤ 114 * (x ⬝ᵥ x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((bed_proj h).le x) (by norm_num : (0:ℝ) ≤ 114))
  rw [reward,pair_form h,bed_form h,Finset.mul_sum]
  exact sum_le_sum fun _ _ => gain_cross_cap he _

theorem fromPair_sym {B : Sq Labels} (hb : B.IsSymm) : (fromPair L R B).IsSymm := by
  rw [IsSymm,fromPair,transpose_sum,sum_comm]
  simp only [transpose_sum,transpose_smul,axes_tr h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· • axes L R j i) (congrFun (congrFun hb.eq j) i)

theorem reward_sym (p q : Bool) : (reward L R p q).IsSymm :=
  fromPair_sym h (gain_sym p q)

end Lattice
end Plaquette
