module

public import Plaquette.TideVary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Linearity of time-ordered matrix coefficients in one odd mark. -/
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

variable [Nonempty κ]

theorem Aligned.flow {F : I → Sq κ} {G : P → I → Sq κ} (h : Aligned i c X Y)
    (g : Switched i c F G) (K : Sq κ) (o : I → ℕ) :
    Aligned i c (integrate (driving K o F) X)
      (fun p => integrate (driving K o (G p)) (Y p)) := by
  have ha := tendsto_pi_nhds.mp
    (step_limit (driving K o F) 0 (x:=fun _ => X) tendsto_const_nhds)
  have hb (p : P) := tendsto_pi_nhds.mp
    (step_limit (driving K o (G p)) 0 (x:=fun _ => Y p) tendsto_const_nhds)
  constructor
  · intro s hs
    exact tendsto_nhds_unique ((ha s).congr' (Eventually.of_forall fun n =>
      (h.pow g K o (dt n) n).full s hs))
      (tendsto_finsetSum _ fun p _ => (hb p s).const_smul (c p))
  · intro s hs p
    exact tendsto_nhds_unique ((ha s).congr' (Eventually.of_forall fun n =>
      (h.pow g K o (dt n) n).free s hs p)) (hb p s)

variable {F : I → α → Sq κ} {G : P → I → α → Sq κ}

theorem Switched.sequence (g : Switched i c F G) (H : α → Sq κ) (o : I → ℕ) (l : List α) :
    Aligned i c (jets H o F l) (fun p => jets H o (G p) l) := by
  induction l with
  | nil =>
    constructor
    · intro s hs
      simp [jets,origin,Finset.nonempty_iff_ne_empty.mp ⟨i,hs⟩]
    · intros; rfl
  | cons z l ih =>
    simp only [jets]
    refine ih.flow (F:=fun j => F j z) (G:=fun p j => G p j z) ⟨?_,?_⟩ (H z) o
    · simp only [g.change,Finset.sum_apply,Pi.smul_apply]
    · exact fun j hj p => congrFun (g.fixed j hj p) z

theorem Switched.result (g : Switched i c F G) (H : α → Sq κ) (o : I → ℕ) (l : List α) :
    jets H o F l univ = ∑ p, c p • jets H o (G p) l univ :=
  (g.sequence H o l).full _ (mem_univ i)

end Tide
end Surface
end Plaquette
