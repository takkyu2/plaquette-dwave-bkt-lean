module

public import Plaquette.TidePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Varying a single odd insertion among finitely many choices. -/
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


variable {P : Type} [Fintype P] {c : P → ℝ} {i : I}
    {X : Table κ I} {Y : P → Table κ I}

structure Aligned (i : I) (c : P → ℝ) (X : Table κ I) (Y : P → Table κ I) : Prop where
  full : ∀ s, i ∈ s → X s = ∑ p, c p • Y p s
  free : ∀ s, i ∉ s → ∀ p, X s = Y p s

structure Switched {A : Type} [AddCommMonoid A] [Module ℝ A]
    (i : I) (c : P → ℝ) (F : I → A) (G : P → I → A) : Prop where
  change : F i = ∑ p, c p • G p i
  fixed : ∀ j, j ≠ i → ∀ p, F j = G p j

omit [DecidableEq I] [Fintype I] [Fintype κ] [DecidableEq κ] in
theorem Aligned.plus {U : Table κ I} {V : P → Table κ I} (h : Aligned i c X Y)
    (g : Aligned i c U V) (r : ℝ) : Aligned i c (X + r • U) (fun p => Y p + r • V p) where
  full s hs := by
    simp only [Pi.add_apply,Pi.smul_apply,h.full s hs,g.full s hs,Finset.smul_sum,smul_add,
      sum_add_distrib,smul_comm r]
  free s hs p := by
    simp only [Pi.add_apply,Pi.smul_apply,h.free s hs p,g.free s hs p]

variable {F : I → Sq κ} {G : P → I → Sq κ}

omit [Fintype I] [DecidableEq κ] in
theorem Aligned.product (h : Aligned i c X Y) (g : Switched i c F G) (s : Fock I)
    (hs : i ∈ s) (j : I) :
    F j * X (s.erase j) = ∑ p, c p • (G p j * Y p (s.erase j)) := by
  by_cases he : j = i
  · subst j
    rw [g.change,Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc,h.free _ (notMem_erase _ _) p]
  rw [h.full _ (mem_erase.mpr ⟨Ne.symm he,hs⟩),Finset.mul_sum]
  exact sum_congr rfl fun p _ => by rw [g.fixed j he p,mul_smul_comm]

end Tide
end Surface
end Plaquette
