module

public import Plaquette.CanopyParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Placing the discrepancy of each component on the rim. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] {r : T → T} {c : Bool → T → ℂ}
variable (a : Fin n) (b : Cycle d) (v : Part → ℝ) (f : Field Part n d)


abbrev Edge (a : Fin n) (d : ℕ) := Bool × Crystal.Slice a d

def hit (p : Edge a d × T) : Half a d × T := (Surface.rim d p.1,p.2)

def delta (c : Bool → T → ℂ) (u : Part → Half a d → ℝ) (z : Half a d × T) :=
  ∑ i, mask c i (cells a b false z.1) z.2 * (u i z.1 : ℂ)

def cross (c : Bool → T → ℂ) (z : Edge a d × T) :=
  ∑ i, mask c i (cells a b false (Surface.rim d z.1)) z.2 * (jump a b (f i) z.1 : ℂ)

theorem pile {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {s : J → I}
    {u : I → ℝ} {v : J → ℝ} (he : SameSum s u v) (g : I → ℂ) (x : I) :
    ∑ j, (if x = s j then g (s j) * (v j : ℂ) else 0) = g x * (u x : ℂ) := by
  have hh := he (fun i => if x = i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at hh
  rw [hh,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : x = s j <;> simp [hj]

theorem place [DecidableEq T] {u : Part → Half a d → ℝ}
    (he : ∀ i, SameSum (Surface.rim d) (u i) (jump a b (f i))) :
    ∑ j, Grove.atom (hit a j) (cross a b f c j) = delta a b c u := by
  funext ⟨x,t⟩
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  simp only [Grove.atom,hit,Prod.mk.injEq,ite_and,sum_ite_irrel,sum_ite_eq,mem_univ,
    ite_true,sum_const_zero]
  have hi (q : Prop) [Decidable q] (k : Part → ℂ) :
      (if q then ∑ i, k i else 0) = ∑ i, if q then k i else 0 := by
    by_cases h : q <;> simp [h]
  simp only [cross,hi]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => pile (he i) (fun y => mask c i (cells a b false y) t) x

end Canopy
end Crystal
end Plaquette
