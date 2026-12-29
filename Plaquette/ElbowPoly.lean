module

public import Plaquette.ElbowLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The shifted family is polynomial in the auxiliary variable. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Stem (edgeBase marked)
open Beads

def kernel (a : ℝ) (l : Form) (F : Family n) (A : Part n) (u : Current n)
    (P : Group n) (B : Part n) :=
  if used l P ⊆ B then
    Beads.pad (edgeBase a (u + shift l P)) (Cable.slice (F (marks l P)) (u + shift l P)) A B else 0

theorem kernel_eq (a : ℝ) (l : Form) (F : Family n) (A : Part n) (u : Current n)
    (hp : P ⊆ available l B) :
    kernel a l F A u P B =
      (F (marks l P) B (cut B u + shift l P):ℂ) * ∏ e ∈ A \ B, edgeBase a u e := by
  have he := allowed.mp hp
  have hc : cut B (u + shift l P) = cut B u + shift l P := by
    funext e
    by_cases h : e ∈ B
    · simp [cut,h]
    simp [cut,h,shift_on l P e (fun hx => h (he hx))]
  rw [kernel,ite_eq_left he,Beads.pad,Cable.slice,hc]
  exact congrArg (_ * ·) (prod_congr rfl fun e h => by
    simp only [edgeBase,Pi.add_apply,shift_on l P e (fun hx => (mem_sdiff.mp h).2 (he hx)),add_zero])

theorem pad_paths (a : ℝ) (l : Form) (F : Family n) (t : ℝ) (u : Current n) (hb : B ⊆ A) :
    Beads.pad (edgeBase a u) (Cable.slice (addPaths l F t) u) A B =
      ∑ P ∈ (available l A).powerset, kernel a l F A u P B * (t:ℂ)^P.card := by
  rw [← sum_subset (powerset_mono.mpr (available_mono (l:=l) hb)) (fun P _ h => by
    rw [kernel,ite_eq_right (mt allowed.mpr (mt mem_powerset.mpr h)),zero_mul])]
  rw [Beads.pad,Cable.slice,addPaths,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun P h => ?_
  rw [kernel_eq a l F A u (mem_powerset.mp h),Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def poly (a : ℝ) (l : Form) (F : Family n) (z : ℂ) (A : Part n) (u : Current n) :=
  ∑ P ∈ (available l A).powerset, marked a (F (marks l P)) A (u + shift l P) (used l P) * z^P.card

theorem poly_line (a : ℝ) (l : Form) (F : Family n) (t : ℝ) (A : Part n) (u : Current n) :
    poly a l F t A u = (Cable.coat a (addPaths l F t) A u:ℂ) := by
  rw [Cable.coat_eq,correction]
  refine Eq.symm ((mob_congr (g:=fun B => ∑ P ∈ (available l A).powerset,
    kernel a l F A u P B * (t:ℂ)^P.card) (fun _ h => pad_paths a l F t u h)).trans ?_)
  rw [mob_sum (available l A).powerset A (fun P B => kernel a l F A u P B * (t:ℂ)^P.card)]
  exact sum_congr rfl fun _ _ => mob_mul ..

theorem poly_smooth (a : ℝ) (l : Form) (F : Family n) (A : Part n) (u : Current n) :
    Differentiable ℂ (fun z => poly a l F z A u) := by
  unfold poly
  fun_prop

end Elbow
end Plaquette
