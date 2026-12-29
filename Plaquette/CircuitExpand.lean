module

public import Plaquette.PoolPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! After reindexing, the dual activity and the width counterterm run through separate boxes of integer-valued functions. -/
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

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

def money (C : Circuit n α) (f : α → ℝ) (A : Finset α) : ℝ := term C.gate f A
def line (C : Circuit n α) (A : Finset α) : Flow n := ∑ i ∈ A, C.wire i

theorem select_circuit (C : Circuit n α) (f : α → ℝ) (z : ℝ) :
    (C.pool f).select z = ∑ A ∈ C.list.powerset,
      AddMonoidAlgebra.single (C.line A,0) (C.money f A : ℂ) := by
  rw [select_formula]
  refine sum_congr rfl fun A _ => ?_
  have he : (∑ i ∈ A, (C.pool f).value i) = (C.line A,0) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,line,pool]
  rw [he]
  by_cases h : Fits C.gate A <;> simp [money,Polymer.term,pool,h]

def batch (C : Circuit n α) (a : ℝ) (i j : ℕ) (f : α → ℝ) (z : ℝ) (I : Flow n) (φ : Face n) :=
  ∑ A ∈ C.list.powerset, ∑ v ∈ grid (Bond n) (Theta.size i),
    ((C.money f A * width a i z v:ℝ) : ℂ) * ∑ m ∈ grid (Site n) j,
        onScale (Theta.root a z) I φ (C.line A + realJ v) 0 m

theorem expand (C : Circuit n α) (a : ℝ) (i j : ℕ) (f : α → ℝ) (z : ℝ)
    (I : Flow n) (φ : Face n) : C.run a i j f z I φ = C.batch a i j f z I φ := by
  rw [run,← readout_select]
  simp only [mix,fullSet,select_join,select_bonds,select_modes,select_circuit]
  rw [show ∀ x y z : Pool.Ring n, x*(y*z)=z*x*y from fun _ _ _ => by ac_rfl]
  simp only [sum_mul]
  simp only [batch,sum_mul,mul_sum,map_sum,AddMonoidAlgebra.single_mul_single,
    readout_one,Prod.mk_add_mk,zero_add,add_zero,mul_one,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => sum_comm

end Circuit

end Seed
end Plaquette
