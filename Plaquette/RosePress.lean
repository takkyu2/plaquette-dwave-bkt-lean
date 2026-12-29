module

public import Plaquette.RoseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A superposition of boundary contractions represents a linear electronic insertion. -/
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

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}

omit [DecidableEq E] in
theorem Print.send (hx : Print hf l X v) (hc : ∀ i, Coupled a (f i) (D (j i))) (w : Line E) :
    Print hf l (X * panel p j w) (fun n => press l f w n *ᵥ v n) := by
  have hh := Print.sum (fun i => (hx.apply (hc i)).smul (w i))
  rw [panel,Finset.mul_sum]
  simp only [mul_smul_comm]
  convert hh using 1
  funext n
  simp only [press,Finset.sum_apply,Pi.smul_apply,Matrix.sum_mulVec,Matrix.smul_mulVec]

def stamp (p : Bool → I → J) (j : E → I) (u v : Line E) :=
  panel p j u false * panel p j v true

omit [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq E] in
theorem panel_comm (p : Bool → I → J) (j : E → I) (u v : Line E) :
    Commute (panel p j u true) (panel p j v false) := by
  simp only [panel,Finset.sum_apply,Pi.smul_apply,single,ite_true,Bool.false_eq_true,ite_false]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ =>
    ((tag_comm _ _).neg_right.smul_left _).smul_right _

omit [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq E] in
theorem stamp_mul (p : Bool → I → J) (j : E → I) (u v w z : Line E) :
    stamp p j u v * stamp p j w z =
      (panel p j w * panel p j u) false * (panel p j z * panel p j v) true := by
  have hc (b : Bool) (u v : Line E) : Commute (panel p j u b) (panel p j v b) := by
    simp only [panel,Finset.sum_apply,Pi.smul_apply]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ =>
      (Commute.smul_left ?_ _).smul_right _
    cases b
    · exact (tag_comm _ _).neg_left.neg_right
    · exact tag_comm _ _
  rw [stamp,stamp,Pi.mul_apply,Pi.mul_apply,(hc false w u).eq,(hc true z v).eq,
    mul_assoc,← mul_assoc (panel p j v true),
    (panel_comm p j v w).eq]
  simp only [mul_assoc]

end Rose
end Surface
end Plaquette
