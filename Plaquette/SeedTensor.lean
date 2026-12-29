module

public import Plaquette.SeedMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Undo aggregation linearly in the first diagonal coefficient. Evaluate at the two adjacent faces. -/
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


def partAt (k : ℕ) (X : Label n) (P : Packet n) :=
  if Coarse.valid 0 X 0 then share X * Test.amplitude (roll 0 k P) 0 false false else 0

theorem partAt_sum (k : ℕ) (X : Label n) (P : α → Packet n) (E : Finset α) :
    partAt k X (∑ i ∈ E, P i) = ∑ i ∈ E, partAt k X (P i) := by
  by_cases hx : Coarse.valid 0 X 0
  · simp only [partAt,hx,ite_true,roll,Test.amplitude]
    change share X * Test.collect _ (evolve _ _) = ∑ i ∈ E, share X * Test.collect _ (evolve _ (P i))
    rw [map_sum,map_sum,mul_sum]
  simp [partAt,hx]

theorem tensor_press (k : ℕ) (h : ∀ i ∈ E, L i ∈ labels n 0) (P : α → Packet n) :
    tensor 0 k (press L P E) 0 false false = ∑ i ∈ E, partAt k (L i) (P i) := by
  rw [← sum_fiberwise_of_maps_to (g:=L) h]
  refine sum_congr rfl fun X _ => ?_
  change partAt k X (∑ i ∈ E with L i = X, P i) = _
  rw [partAt_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem partAt_edge (k : ℕ) (hs : 6 < side n) (u : Bond n) (m : ℤ) (c : ℝ) :
    partAt k (seats u) ((c:ℂ) • letter s 0 0 (digit u m)) =
      if 0 ∈ seats u ∧ u.2 = true then
        (↑(c * (m:ℝ)^2 * gaussian s (edgeRate k u) m / (2*s^2):ℝ):ℂ)
      else 0 := by
  rcases u with ⟨x,i⟩
  by_cases ho : (0:Site n) ∈ seats (x,i)
  · have h₁ : Coarse.valid 0 (seats (x,i)) 0 := ⟨(seats_tiles _).le,ho⟩
    have h₂ : share (seats (x,i)) = (2:ℂ)⁻¹ := by
      have hx := seats_pair (x,i)
      simp only [share,seats,card_insert_of_notMem (mt mem_singleton.mp hx),card_singleton]
      norm_num
    have hm := digit_amplitude (s:=s) (m₀:=m) k hs ho
    rw [partAt,ite_eq_left h₁,Test.amplitude,roll,map_smul,act_smul,h₂]
    unfold Test.amplitude roll at hm
    rw [hm]
    cases i <;> simp [ho]
    ring
  simp [partAt,Coarse.valid,ho]

end Seed
end Plaquette
