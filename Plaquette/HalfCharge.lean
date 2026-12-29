module

public import Plaquette.HalfCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The jump is the entire discrepancy between the original and the copied Laplacians. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable (a : Fin n) (b : Cycle d)

theorem same_test {X : Type} [Fintype X] [DecidableEq X] (u v : X → ℝ)
    (h : ∀ t : X → ℝ, ∑ i, u i * t i = ∑ i, v i * t i) : u = v := by
  funext x
  simpa [atomAt] using h (atomAt x)

theorem jump_graft (l r : Half a d → ℝ) (p : Bool × Crystal.Slice a d) :
    jump a b (graft a b l r) p = l (Surface.rim d p) - r (Surface.rim d p) := by
  exact congrArg₂ (· - ·) (congrFun (graft_left a b l r) _) (congrFun (graft_right a b l r) _)

theorem jump_duplicate (f : Grid n d → ℝ) (s : Bool) (p : Bool × Crystal.Slice a d) :
    jump a b (duplicate a b f s) p = 0 := by rw [duplicate,jump_graft,sub_self]

theorem dir_copy (f : Grid n d → ℝ) (s : Bool) :
    dir (duplicate a b f s) (duplicate a b f s) =
      2 * internalDir a (f ∘ cells a b s) (f ∘ cells a b s) := by
  rw [split_dir a b]
  simp only [jump_duplicate,zero_mul,sum_const_zero,add_zero]
  simp only [duplicate,graft_left,graft_right,
    two_mul]

theorem dir_average (f : Grid n d → ℝ) :
    dir f f =
      (dir (duplicate a b f false) (duplicate a b f false) +
      dir (duplicate a b f true) (duplicate a b f true))/2 +
      ∑ p, jump a b f p ^ 2 := by
  rw [dir_copy,dir_copy,split_dir a b]
  simp only [sq]
  ring

theorem test_graft (f : Grid n d → ℝ) (l r : Half a d → ℝ) :
    (∑ i, (lap f ∘ cells a b false) i * l i) +
        (∑ i, (lap f ∘ cells a b true) i * r i) =
      internalDir a (f ∘ cells a b false) l + internalDir a (f ∘ cells a b true) r +
        ∑ p, jump a b f p * (l (Surface.rim d p) - r (Surface.rim d p)) := by
  have he := lap_apply f (graft a b l r)
  rw [divide_cells a b,Finset.sum_add_distrib,split_dir a b,graft_left,graft_right] at he
  simp only [jump_graft,show ∀ i, graft a b l r (cells a b false i) = l i from
    congrFun (graft_left a b l r),show ∀ i, graft a b l r (cells a b true i) = r i from
    congrFun (graft_right a b l r)] at he
  exact he

theorem test_half (f : Grid n d → ℝ) (s : Bool) (t : Half a d → ℝ) :
    ∑ i, (lap f ∘ cells a b s) i * t i =
    internalDir a (f ∘ cells a b s) t +
      Local.polarity s * ∑ p, jump a b f p * t (Surface.rim d p) := by
  cases s
  · simpa [internal_zero,Local.polarity] using test_graft a b f t 0
  · simpa [internal_zero,Local.polarity] using test_graft a b f 0 t

theorem test_copy (f : Grid n d → ℝ) (s u : Bool) (t : Half a d → ℝ) :
    ∑ i, (lap (duplicate a b f s) ∘ cells a b u) i * t i =
      internalDir a (f ∘ cells a b s) t := by
  rw [test_half a b]
  simp only [jump_duplicate,zero_mul,sum_const_zero,mul_zero,add_zero]
  cases u <;> simp only [duplicate,graft_left,graft_right]

theorem lap_copies (f : Grid n d → ℝ) :
    Panel (cells a b) (Surface.rim d) (lap f)
      (lap (duplicate a b f false)) (lap (duplicate a b f true)) (jump a b f) := by
  refine ⟨same_test _ _ (fun t => by rw [test_copy,test_copy]),
    same_test _ _ (fun t => by rw [test_copy,test_copy]),?_⟩
  let h := lap f ∘ cells a b false - lap (duplicate a b f false) ∘ cells a b false
  have hs : SameSum (Surface.rim d) h (jump a b f) := by
    intro t
    simp only [h,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    change (∑ i, (lap f ∘ cells a b false) i * t i) -
      (∑ i, (lap (duplicate a b f false) ∘ cells a b false) i * t i) = _
    rw [test_half a b,test_copy a b]
    simp [Local.polarity]
  refine ⟨h,hs,by unfold h; abel,same_test _ _ fun t => ?_⟩
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [test_half a b,test_copy a b,hs]
  simp [Local.polarity,sub_eq_add_neg]


end Crystal
end Plaquette
