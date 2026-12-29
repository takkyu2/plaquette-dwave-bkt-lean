module

public import Plaquette.RigSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The grand canonical sector is the full Fock trace, also at complex current variables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

open NormedSpace
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def allModes (ι : Type) [DecidableEq ι] : Sector ι none ≃ Fock ι :=
  Equiv.subtypeUnivEquiv fun _ => Or.inl rfl

def view (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Matrix.reindexAlgEquiv ℂ ℂ (allModes ι).symm

theorem view_block (A : Op ι) : view ι (liftR A) = liftR (block none A) := rfl
theorem view_exp (A : CM (Fock ι)) : view ι (exp A) = exp (view ι A) :=
  map_exp (view ι) (view ι).toLinearMap.continuous_of_finiteDimensional _
theorem view_trace (A : CM (Fock ι)) : (view ι A).trace = A.trace :=
  Equiv.sum_comp (allModes ι) (fun i => A i i)

theorem view_gen (A : Op ι) (T : Bond n → Op ι) (z : LinkField n) :
    view ι (gen A T 1 z) =
      gen (block none A) (fun e => block none (T e)) 1 z := by
  simp only [gen,map_add,map_sum,map_smul,view_block]
  rfl

theorem view_link (A : Op ι) (T : Bond n → Op ι) (B : Op ι) (z : LinkField n) :
    linkTrace A T B 1 z =
      linkTrace (block none A) (fun e => block none (T e)) (block none B) 1 z := by
  rw [linkTrace,← view_trace,map_mul,view_exp,view_block,view_gen]
  rfl

theorem one_block (ι : Type) [Fintype ι] [DecidableEq ι] :
    block none (1:Op ι) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [block]
  simp [block,h,show i.val ≠ j.val from mt Subtype.ext h]

end Track
end Plaquette
