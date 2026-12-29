module

public import Plaquette.TideArray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Positivity after deleting exactly the equal-block terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

variable [Fintype S]

omit [Fintype J] [DecidableEq J] in
theorem outside {X : Block S J} (h : ∀ s t, s ≠ t → φ (X s * X t) ≤ 0) :
    0 ≤ sep φ X X := by
  classical
  rw [sep_eq,sub_nonneg,same,total,neg_le_neg_iff,Finset.sum_mul,map_sum]
  refine sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum,map_sum,← add_sum_erase _ _ (mem_univ s)]
  exact add_le_of_nonpos_right (sum_nonpos fun t ht => h s t (mem_erase.mp ht).1.symm)

omit [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq κ] in
theorem Interval.swap {M N : Sq κ} (h : Interval φ e g E Z M N) :
    Interval φ g e E Z N M := by
  intro i j x y
  have hcomm : Commute (mark g i j) (mark e x y) := by
    unfold mark
    repeat' first | apply Commute.mul_left | apply Commute.mul_right | exact tag_comm _ _
  rw [hcomm.eq,h]
  simp only [Matrix.mul_assoc]
  congr 1
  simpa only [Matrix.mul_assoc] using trace_mul_comm (E x y * (M * Mᵀ)) (E i j * (N * Nᵀ))

def positive [LinearOrder S] (h : Transport V f U)
    (hi : ∀ s t, s < t → ∃ M N : Sq κ, Interval φ (f s) (f t) E Z M N)
    (hs : ∀ i j, (Current E (U i) (U j))ᵀ = -Current E (U i) (U j))
    (hz : 0 < Z) : Positive φ V where
  space := LinearMap.range (assemble V)
  contains := contains V
  good := by
    rintro _ ⟨c,rfl⟩
    apply outside
    intro s t hn
    obtain ⟨M,N,hI⟩ : ∃ M N : Sq κ, Interval φ (f s) (f t) E Z M N := by
      rcases lt_or_gt_of_ne hn with hst|hst
      · exact hi s t hst
      obtain ⟨M,N,hI⟩ := hi t s hst
      exact ⟨N,M,hI.swap⟩
    rw [h.trace_eq hI]
    exact div_nonpos_of_nonpos_of_nonneg (skew_nonpos (skew_sum hs c)) hz.le

end Tide
end Surface
end Plaquette
