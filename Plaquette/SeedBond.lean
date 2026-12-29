module

public import Plaquette.WordUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two dual faces adjoining a primal edge always occupy exactly one tile at the starting scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

variable {i l : Bool} {u v : Bond n} {m₀ : ℤ}


def seats (u : Bond n) : Label n := {u.1,u.1-step (!u.2)}
def pin (u : Bond n) : Flow n := fun i => if u.2 = i then dot u.1 else 0
def digit (u : Bond n) (m : ℤ) : Word n := ((m:ℝ) • pin u,0)

theorem head_seat (u : Bond n) : u.1 ∈ seats u := by simp [seats]
theorem seats_pair (u : Bond n) : u.1 ≠ u.1-step (!u.2) := by
  intro h
  apply step_ne_zero (n:=n) (!u.2)
  exact (sub_sub_self u.1 (step (!u.2))).symm.trans (by rw [← h,sub_self])

theorem seats_close (hx : x ∈ seats u) (hy : y ∈ seats u) : R (x-y) ≤ 1 := by
  have h : R (u.1-step (!u.2)-u.1) ≤ 1 := by
    simpa [R_zero] using backward_radius u.1 u.1 (!u.2)
  simp only [seats,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp [R_zero]
  · rw [reverse_dist]; exact h
  · exact h
  simp [R_zero]

theorem seats_label (u : Bond n) : seats u ∈ labels n 0 :=
  mem_labels.mpr ⟨⟨_,head_seat u⟩, fun _ hx _ hy =>
    .step hx hy ((seats_close hx hy).trans (by norm_num [reach,spanR]))⟩

theorem seats_tiles (u : Bond n) : tiles 0 (seats u) = 1 := by
  refine le_antisymm ?_ (tiles_one _ ⟨_,head_seat u⟩)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact spaced _ _ _ hx _ hy ((seats_close (centers_in _ _ hx) (centers_in _ _ hy)).trans
    (span_pos _))

theorem pin_mass (u : Bond n) : weight (pin u) = 1 := by
  rcases u with ⟨x,_|_⟩ <;> simp [weight,mass,pin,dot,Pi.single_apply,apply_ite abs]

theorem pin_edge (u : Bond n) (I : Flow n) : edge (pin u) I = I u.2 u.1 := by
  rcases u with ⟨x,_|_⟩ <;> simp [edge,pin,dot_eq]

theorem pin_cost (u : Bond n) : Height.cost (pin u) = 1 := by
  simp [Height.cost,pin_edge,pin,dot]

theorem digit_local (u : Bond n) (m : ℤ) : Local (seats u) (digit u m) := by
  refine ⟨fun i x hx => ?_,fun x hx => by simp [digit,Jacobi.z] at hx⟩
  by_cases he : x = u.1
  · exact ⟨_,head_seat u,by simp [he,R_zero]⟩
  by_cases hi : u.2 = i <;> simp [digit,pin,dot,he,hi] at hx

theorem digit_weight (u : Bond n) (m : ℤ) :
    fee s (digit u m) = Real.exp (34/100/s^2*|(m:ℝ)|) := by
  simp [fee,bill,digit,weight_scale,pin_mass,mass,Jacobi.z]

end Seed
end Plaquette
