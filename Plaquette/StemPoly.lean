module

public import Plaquette.StemMob
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Expand the marked activity as an explicit polynomial before applying any complex bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Beads

def kernel (a : ℝ) (D : ℕ) (F : Errors n) (A : Part n) (u : Current n)
    (P : Group n) (B : Part n) :=
  if used D P ⊆ B then
    Beads.pad (edgeBase a (u + shift D P)) (Cable.slice F (u + shift D P)) A B else 0

theorem kernel_eq (a : ℝ) (D : ℕ) (F : Errors n) (A : Part n) (u : Current n)
    (hp : P ⊆ available D B) :
    kernel a D F A u P B =
      (F B (cut B u + shift D P):ℂ) * ∏ e ∈ A \ B, edgeBase a u e := by
  have he := allowed.mp hp
  have hc : cut B (u + shift D P) = cut B u + shift D P := by
    funext e
    by_cases h : e ∈ B
    · simp [cut,h]
    simp [cut,h,shift_on D P e (fun hx => h (he hx))]
  rw [kernel,ite_eq_left he,Beads.pad,Cable.slice,hc]
  exact congrArg (_ * ·) (prod_congr rfl fun e h => by
    simp only [edgeBase,Pi.add_apply,shift_on D P e (fun hx => (mem_sdiff.mp h).2 (he hx)),add_zero])

theorem pad_paths (a : ℝ) (D : ℕ) (F : Errors n) (t : ℝ) (u : Current n) (hb : B ⊆ A) :
    Beads.pad (edgeBase a u) (Cable.slice (addPaths D F t) u) A B =
      ∑ P ∈ (available D A).powerset, kernel a D F A u P B * (t:ℂ)^P.card := by
  rw [← sum_subset (powerset_mono.mpr (available_mono (D:=D) hb)) (fun P _ h => by
    rw [kernel,ite_eq_right (mt allowed.mpr (mt mem_powerset.mpr h)),zero_mul])]
  rw [Beads.pad,Cable.slice,addPaths,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun P h => ?_
  rw [kernel_eq a D F A u (mem_powerset.mp h),Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def poly (a : ℝ) (D : ℕ) (F : Errors n) (z : ℂ) (A : Part n) (u : Current n) :=
  ∑ P ∈ (available D A).powerset, marked a F A (u + shift D P) (used D P) * z^P.card

theorem poly_line (a : ℝ) (D : ℕ) (F : Errors n) (t : ℝ) (A : Part n) (u : Current n) :
    poly a D F t A u = (Cable.coat a (addPaths D F t) A u:ℂ) := by
  rw [Cable.coat_eq,correction]
  refine Eq.symm ((mob_congr (g:=fun B => ∑ P ∈ (available D A).powerset,
    kernel a D F A u P B * (t:ℂ)^P.card) (fun _ h => pad_paths a D F t u h)).trans ?_)
  rw [mob_sum (available D A).powerset A (fun P B => kernel a D F A u P B * (t:ℂ)^P.card)]
  exact sum_congr rfl fun _ _ => mob_mul ..

theorem poly_smooth (a : ℝ) (D : ℕ) (F : Errors n) (A : Part n) (u : Current n) :
    Differentiable ℂ (fun z => poly a D F z A u) := by
  unfold poly
  fun_prop

end Stem
end Plaquette
