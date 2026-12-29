module

public import Plaquette.CloudTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Cyclically choose two axes and use both signs. Only separation of the neighbours is required. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

variable {V D : Type} [Fintype V] [Fintype D] [Nonempty D]

def visit (T : D → V ≃ V) (r : D ≃ D) (a : D) (x : V) (i : Leg) :=
  let t := T (if i.1 then r a else a)
  if i.2 then t.symm x else t x

def survey (T : D → V ≃ V) (r : D ≃ D) (a : D) (x : V) : Hub → V
  | none => x
  | some i => visit T r a x i

structure Compass (V D : Type) where
  T : D → V ≃ V
  r : D ≃ D
  distinct : ∀ a x, Function.Injective (survey T r a x)

namespace Compass
variable (G : Compass V D)

def nearby (f : V → V → ℝ) := (∑ a, ∑ x, f x (G.T a x)) / Fintype.card D

def around (f : V → V → ℝ) (a : D) (x : V) :=
  avg fun i => f x (visit G.T G.r a x i)

def mean (f : D → V → ℝ) := (∑ a, ∑ x, f a x) / Fintype.card D

theorem mean_const (f : V → ℝ) : mean (D := D) (fun _ => f) = ∑ x, f x := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

omit [Nonempty D] in
theorem mean_around (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    mean (G.around f) = G.nearby f := by
  have he (a : D) : ∑ x, f x ((G.T a).symm x) = ∑ x, f x (G.T a x) := by
    rw [← Equiv.sum_comp (G.T a) (fun x => f x ((G.T a).symm x))]
    exact sum_congr rfl fun x _ => by rw [Equiv.symm_apply_apply,hf]
  have hh := Equiv.sum_comp G.r (fun a => ∑ x, f x (G.T a x))
  simp only [mean,nearby,around,avg,four_sum,visit,Bool.false_eq_true,ite_false,ite_true,
    ← sum_div,sum_add_distrib,he,hh]
  ring

theorem mean_neighbours (f : V → ℝ) :
    mean (G.around (fun _ => f)) = ∑ x, f x := by
  have he (a : D) := Equiv.sum_comp (G.T a) f
  have hh (a : D) := Equiv.sum_comp (G.T a).symm f
  simp only [mean,around,avg,four_sum,visit,Bool.false_eq_true,ite_false,ite_true,
    ← sum_div,sum_add_distrib,he,hh,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

end Compass

end Stellar
end Plaquette
