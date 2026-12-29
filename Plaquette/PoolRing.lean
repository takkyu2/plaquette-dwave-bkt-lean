module

public import Plaquette.OwnerGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unintegrated group algebra keeps both types of additive labels until all choices have been summed. -/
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

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

abbrev Ring (n : ℕ) := AddMonoidAlgebra ℂ (Word n)

def select (F : Pool n α) (z : ℝ) : Ring n :=
  gas F.gate (fun i => AddMonoidAlgebra.single (F.value i) (F.wt z i)) F.list

def readout (s : ℝ) (I : Flow n) (φ : Face n) : Ring n →ₗ[ℂ] ℂ where
  toFun P := Finsupp.linearCombination ℂ (fun w : Word n => onScale s I φ w.1 0 w.2) P.coeff
  map_add' P Q := by simp
  map_smul' c P := by simp

theorem readout_one (s : ℝ) (I : Flow n) (φ : Face n) (w : Word n) (c : ℂ) :
    readout s I φ (AddMonoidAlgebra.single w c) = c * onScale s I φ w.1 0 w.2 := by
  simp [readout]

theorem select_join (F : Pool n α) (G : Pool n β) (z : ℝ) :
    (F.join G).select z = F.select z * G.select z := by
  unfold select join
  exact split_gas ..

theorem select_formula (F : Pool n α) (z : ℝ) :
    F.select z = ∑ A ∈ F.list.powerset,
      AddMonoidAlgebra.single (∑ i ∈ A, F.value i) (term F.gate (F.wt z) A) := by
  refine sum_congr rfl fun A _ => ?_
  by_cases h : Fits F.gate A
  · simp only [term,h,ite_true,AddMonoidAlgebra.prod_single]
  simp [term,h]

theorem readout_select (F : Pool n α) (z s : ℝ) (I : Flow n) (φ : Face n) :
    readout s I φ (F.select z) = series s I φ F.gate F.list F.value (F.wt z) := by
  rw [select_formula,map_sum]
  exact sum_congr rfl fun _ _ => readout_one ..

end Pool

end Seed
end Plaquette
