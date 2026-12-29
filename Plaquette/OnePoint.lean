module

public import Plaquette.SpinTime
public import Plaquette.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Diagonal translational invariance of the two-clock form by bond reflections. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)


theorem half_injective (a : Fin n) (b : Cycle d) (s : Bool) :
    Function.Injective (cells a b s) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  have hx := Prod.mk.inj ((flat a d).symm.injective h)
  refine Prod.ext ?_ hx.2
  cases s
  · exact Sum.inl.inj (halves_inj b (a₁ := .inl i) (a₂ := .inl j) hx.1)
  · exact Sum.inr.inj (halves_inj b (a₁ := .inr i) (a₂ := .inr j) hx.1)

theorem half_disjoint (a : Fin n) (b : Cycle d) (i j : Half a d) :
    cells a b false i ≠ cells a b true j := by
  intro h
  exact Crystal.separate b i.1 j.1 (Prod.mk.inj ((flat a d).symm.injective h)).1

theorem response_side (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (a : Fin n) (b : Cycle d) (i : Half a d) :
    responseQ hd hn g β N (atomAt (cells a b false i)) =
    responseQ hd hn g β N (atomAt (cells a b true i)) := by
  apply response_reflect a b hd hn he hg hβ
  · funext j
    simp only [Function.comp_apply,atomAt,(half_injective a b _).eq_iff]
  · funext j
    simp only [Function.comp_apply,atomAt,ite_eq_right (half_disjoint a b _ _),
      ite_eq_right (half_disjoint a b _ _).symm]

theorem response_value (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (x y : Grid n d) :
    responseQ hd hn g β N (atomAt x) = responseQ hd hn g β N (atomAt y) := by
  refine fixed_dirs (fun u => responseQ hd hn g β N (atomAt u)) ?_ x y
  intro a z
  obtain ⟨⟨i,t⟩,rfl⟩ := (flat a d).symm.surjective z
  change responseQ hd hn g β N (atomAt (step a (cell a i t))) =
    responseQ hd hn g β N (atomAt (cell a i t))
  have hh := response_side hd hn he hg hβ a (i+1) (0,t)
  have hb : Crystal.back (i+1) 0 = i := add_right_cancel (behind (i+1))
  simpa only [along,cells,in_front,Bool.false_eq_true,ite_false,ite_true,hb] using hh

variable {X κ : Type} [Fintype X] [DecidableEq X]

theorem mass_point (x : X) : Time.mass (atomAt x) = 1 := by
  simp [Time.mass,atomAt,apply_ite abs]

theorem mass_sub_points (x y : X) : Time.mass (atomAt x - atomAt y) ≤ 2 := by
  refine (sum_le_sum (fun i _ => abs_sub (atomAt x i) (atomAt y i))).trans ?_
  rw [sum_add_distrib]
  change Time.mass (atomAt x) + Time.mass (atomAt y) ≤ _
  norm_num [mass_point]

theorem mix_point (x : X) (A : X → Sq κ) : mix (atomAt x) A = A x := by
  simp [mix,atomAt,ite_smul]

theorem mix_sub_points (x y : X) (A : X → Sq κ) :
    mix (atomAt x - atomAt y) A = A x - A y := by
  simp only [mix,Pi.sub_apply,sub_smul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (mix_point x A) (mix_point y A)

end Crystal
end Plaquette
