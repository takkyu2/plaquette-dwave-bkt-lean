module

public import Plaquette.RosePrint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insertion of one further label, including the coincidence terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {I J κ C α τ : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype τ] [DecidableEq τ]
    {H : α → Sq τ} {l : List α} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J} {Z : ℝ}

variable {X Y : Bool → Insert J} {v u : Atlas C l} {hf : Frame H F a P D p}


def bump (i : I) (c : Book I) : Book I := fun s => if i ∈ s then c (s.erase i) else 0

omit [Fintype I] in
theorem bump_on (i : I) (c : Book I) (s : Fock I) (hi : i ∉ s) :
    bump i c (insert i s) = c s := by simp [bump,hi]

theorem bump_sum (i : I) (c : Book I) {E : Type} [AddCommMonoid E] [Module ℝ E]
    (g : Fock I → E) :
    ∑ t, bump i c t • g t = ∑ s, c s • (if i ∈ s then 0 else g (insert i s)) := by
  have hl : ∑ t, bump i c t • g t = ∑ t ∈ univ.filter (fun t => i ∈ t), bump i c t • g t := by
    rw [sum_filter]; refine sum_congr rfl fun t _ => ?_
    by_cases ht : i ∈ t <;> simp [ht,bump]
  rw [hl, ← show ∑ s ∈ univ.filter (fun s => i ∉ s), c s • g (insert i s) =
    ∑ s, c s • (if i ∈ s then 0 else g (insert i s)) by
      rw [sum_filter]; refine sum_congr rfl fun s _ => ?_
      by_cases hs : i ∈ s <;> simp [hs]]
  symm
  refine sum_bij' (fun s _ => insert i s) (fun t _ => t.erase i)
    (by simp) (by simp) ?_ ?_ ?_
  · intro s hs; exact erase_insert (mem_filter.mp hs).2
  · intro t ht; exact insert_erase (mem_filter.mp ht).2
  · intro s hs
    have hi := (mem_filter.mp hs).2
    rw [bump_on _ _ _ hi]

def single (p : Bool → I → J) (i : I) (b : Bool) : Insert J :=
  if b then tag (p true i) else -tag (p false i)

def further (a : Slice C κ α) (D : I → Duo κ α) (l : List α) (i : I) (c : Book I) : Atlas C l :=
  fun n => ∑ s, c s • (if i ∈ s then 0 else slab a l D (insert i s) n)

end Rose
end Surface
end Plaquette
