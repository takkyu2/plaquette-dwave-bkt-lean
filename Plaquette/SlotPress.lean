module

public import Plaquette.SlotCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Regrouping by the original slot is just summation over options at a fixed connected label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


theorem press_home {R : Type} [CommSemiring R] (j : ℕ) (f : Slot n → R) (X : Label n) :
    press home f (slots n j) X =
      if X ∈ labels n j then f (X,none)+∑ o, f (X,some o) else 0 := by
  rw [press,sum_filter,slots_sum]
  by_cases hx : X ∈ labels n j
  · rw [ite_eq_left hx,sum_eq_single_of_mem X hx]
    · simp [home]
    intro Y _ h; simp [home,h]
  rw [ite_eq_right hx]
  exact sum_eq_zero fun Y hy => by
    have h : Y ≠ X := fun e => hx (e ▸ hy)
    simp [home,h]

def restrictTo {R : Type} [Zero R] (j : ℕ) (u : Label n → R) (X : Label n) :=
  if X ∈ labels n j then u X else 0

theorem press_input {R : Type} [CommSemiring R] (j : ℕ) (u : Label n → R) :
    press home (basal u) (slots n j) = restrictTo j u := by
  funext X; simp [press_home,basal,retain,restrictTo]

theorem gas_slots {R : Type} [CommSemiring R] (j a : ℕ) (u : Label n → R) :
    gas (graph a home) (basal u) (slots n j) = gas (band n a) u (labels n j) := by
  rw [gas_press (H:=band n a) (p:=home) (S:=labels n j) (fun _ _ _ _ => Iff.rfl)
    (fun _ hz => mem_slots.mp hz),press_input]
  exact gas_congr (fun _ hx => ite_eq_left hx) _

def singleSite {R : Type} [AddCommMonoid R] (f : Site n → R) (X : Label n) :=
  ∑ o, if ({o}:Label n) = X then f o else 0

def atSite {R : Type} [AddCommMonoid R] (j : ℕ) (v : Label n → Site n → R) (o : Site n) :=
  ∑ X ∈ labels n j, funded j v X o

theorem press_place {R : Type} [CommSemiring R] (j : ℕ)
    (u : Label n → R) (v : Label n → Site n → R) :
    press (place j) (retain u (funded j v)) (slots n j) =
      restrictTo j u + singleSite (atSite j v) := by
  funext X
  rw [press,sum_filter,slots_sum,sum_add_distrib,Pi.add_apply,restrictTo,singleSite]
  congr 1
  · simp only [place,retain]
    by_cases hx : X ∈ labels n j
    · rw [ite_eq_left hx,sum_eq_single_of_mem X hx]
      · simp
      exact fun _ _ h => ite_eq_right h
    rw [ite_eq_right hx]
    exact sum_eq_zero fun Y hy => ite_eq_right (fun h : Y = X => hx (h ▸ hy))
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [atSite]
  by_cases hx : ({o}:Label n) = X
  · rw [ite_eq_left hx]
    exact sum_congr rfl fun Y _ => by by_cases h : valid j Y o <;> simp [place,retain,funded,h,hx]
  rw [ite_eq_right hx]
  exact sum_eq_zero fun Y _ => by by_cases h : valid j Y o <;> simp [place,retain,funded,h,hx]

end Coarse
end Plaquette
