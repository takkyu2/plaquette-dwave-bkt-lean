module

public import Plaquette.PoolGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Products of ordinary sums over the extra integer label of each address. -/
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

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

variable {R : Type} [CommSemiring R]

def equal (α : Type) : Contact α := ⟨Eq,fun _ => rfl,fun h => h.symm⟩

theorem equal_gas (u : α → R) (A : Finset α) :
    gas (equal α) u A = ∏ i ∈ A, (1+u i) := by
  have hh (S : Finset α) : Fits (equal α) S := fun _ _ _ _ => id
  simp [gas,term,hh,prod_one_add]

theorem owner_gas [Fintype α] [DecidableEq α] (u : α × ℤ → R) (U : Finset ℤ) :
    gas (owner α) u (univ ×ˢ U) = ∏ i, (1 + ∑ k ∈ U, u (i,k)) := by
  rw [gas_press (p:=Prod.fst) (H:=equal α) (S:=univ) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => mem_univ _),equal_gas]
  refine prod_congr rfl fun i _ => congrArg (1+·) ?_
  simp only [press,sum_filter,sum_product]
  rw [sum_comm]
  simp

def grid (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) :=
  Fintype.piFinset (fun _ : α => Theta.band N)

@[simp] theorem mem_grid [Fintype α] [DecidableEq α] {m : α → ℤ} :
    m ∈ grid α i ↔ ∀ x, |m x| ≤ (i:ℤ) := by
  simp [grid,Fintype.mem_piFinset]

theorem grid_gas [Fintype α] [DecidableEq α] (u : α × ℤ → R)
    (v : α → ℤ → R) (hv : ∀ x, 1 + ∑ k ∈ U, u (x,k) = ∑ k ∈ Theta.band i, v x k) :
    gas (owner α) u (univ ×ˢ U) = ∑ g ∈ grid α i, ∏ x, v x (g x) := by
  rw [owner_gas]
  simp_rw [hv]
  exact prod_univ_sum (fun _ : α => Theta.band i) v

end Seed
end Plaquette
