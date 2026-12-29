module

public import Plaquette.TideAgree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Propagation of the single-label relation by the generator and its exponential. -/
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

variable {F : I → Sq κ} {G : P → I → Sq κ}

theorem Aligned.step (h : Aligned i c X Y) (g : Switched i c F G) (K : Sq κ) (o : I → ℕ) :
    Aligned i c (driving K o F X) (fun p => driving K o (G p) (Y p)) where
  full s hs := by
    simp only [drive,h.full s hs,Finset.mul_sum,mul_smul_comm,smul_add,sum_add_distrib,Finset.smul_sum]
    congr 1
    rw [sum_comm (s:=univ) (t:=s)]
    refine sum_congr rfl fun j _ => ?_
    rw [h.product g s hs j,Finset.smul_sum]
    exact sum_congr rfl fun p _ => smul_comm _ _ _
  free s hs p := by
    rw [drive,drive,h.free s hs p]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [g.fixed j (ne_of_mem_of_not_mem hj hs) p,h.free _ (fun h => hs (mem_of_mem_erase h)) p]


theorem Aligned.pow (h : Aligned i c X Y) (g : Switched i c F G)
    (K : Sq κ) (o : I → ℕ) (r : ℝ) (n : ℕ) :
    Aligned i c ((approx (driving K o F) 0 r ^ n) X)
      (fun p => (approx (driving K o (G p)) 0 r ^ n) (Y p)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp]
    simpa [approx] using! ih.plus (ih.step g K o) r

end Tide
end Surface
end Plaquette
