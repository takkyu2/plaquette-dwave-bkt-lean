module

public import Plaquette.BaseWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Polarize the finite surface Gram identity before taking the time limit. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]

variable {J Y : Type} [Fintype J]


variable {x : I → ℝ} {X : J → I → ℝ} {D : J → J → I → ℝ}
    {p q : J → ℝ} {T S : Sq I}

def measure (x : I → ℝ) (X : J → I → ℝ) (D : J → J → I → ℝ)
    (p q : J → ℝ) := (germOf x X D p).gram (germOf x X D q)

theorem measure_scale (r : ℝ) :
    measure x X D (r • p) (r • q) = r^2*measure x X D p q := by
  have he (r : ℝ) (v : J → ℝ) (A : J → I → ℝ) :
      combine (r • v) A = r • combine v A := by
    simp only [combine,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]
  have ht (r : ℝ) (v : J → ℝ) :
      together (r • v) (r • v) D = r^2 • together v v D := by
    simp only [together,combine,smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 1; ring
  simp only [measure,Germ.gram,germOf,ht,he,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem merge_rep (h : Represents x X D p T) (k : Represents x X D q S) :
    Represents x X D (p+q) (T+S) := by
  constructor
  · rw [combine_add,h.first,k.first,add_mulVec]
  intro v
  rw [together_add,h.second,k.second,add_mulVec]

theorem sub_rep (h : Represents x X D p T) (k : Represents x X D q S) :
    Represents x X D (p-q) (T-S) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact merge_rep h k.neg

theorem across_value (h : Represents x X D p T) :
    (measure x X D p p - measure x X D p (-p)) / 4 = size (T *ᵥ x) := by
  simp only [measure,Germ.gram,germOf,h.second,h.neg.second,h.first,h.neg.first,neg_mulVec,
    mulVec_neg,neg_neg,dotProduct_neg,size]
  ring

theorem half_value (h : Represents x X D p T) :
    measure x X D p 0 = x ⬝ᵥ ((T*T) *ᵥ x) := by
  have he (v : J → I → ℝ) : combine 0 v = 0 := by simp [combine]
  simp only [measure,Germ.gram,germOf,h.second,h.first,show together 0 0 D = 0 from he _,
    he,dotProduct_zero,mul_zero,add_zero,mulVec_mulVec]
  exact dotProduct_comm _ _

theorem along_value (h : Represents x X D p T) (k : Represents x X D q S) (hc : Commute T S) :
    (measure x X D (p+q) 0 - measure x X D (p-q) 0) / 4 = x ⬝ᵥ ((T*S) *ᵥ x) := by
  rw [half_value (merge_rep h k),half_value (sub_rep h k)]
  simp only [add_mul,mul_add,sub_mul,mul_sub,hc.eq,add_mulVec,sub_mulVec,dotProduct_add,dotProduct_sub]
  ring

end Phase

end Surface
end Plaquette
