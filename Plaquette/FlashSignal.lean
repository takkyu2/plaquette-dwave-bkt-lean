module

public import Plaquette.FlashPencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! An orthogonal family of two-component sparse boundary signals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

variable (a : Fin n)

def gate (i : Slot (Face a d)) (b h : Bool) : Gate a d :=
  (i.1,.inl (duet i.2.2.1 b),h,i.2.1)

def emit (r : ℝ) (i : Slot (Face a d)) (b : Bool) : Signal (Gate a d) Bool :=
  fun t => if t then ∑ h, basis S σ i.2.2.2 h • spur r (gate a i b h) else 0

omit [Fintype κ] [DecidableEq κ] in
theorem emit_insert (r : ℝ) (i : Slot (Face a d)) (b : Bool) (F : Gate a d → Sq κ) :
    ∑ c, emit S σ a r i b true c • F c =
    ∑ h, basis S σ i.2.2.2 h • r • F (gate a i b h) := by
  simp only [emit,ite_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,mul_smul]
  rw [sum_comm]
  simp only [← Finset.smul_sum,spur_insert]

def aligned (i j : Slot (Face a d)) (b c : Bool) :=
  i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ b = c

theorem gate_eq (i j : Slot (Face a d)) (b c h k : Bool) :
    gate a i b h = gate a j c k ↔ aligned a i j b c ∧ h = k := by
  simp only [gate,Prod.mk.injEq,Sum.inl.injEq,duet_inj,aligned]; tauto

theorem aligned_eq (i j : Slot (Face a d)) (b c : Bool) :
    i = j ∧ b = c ↔ aligned a i j b c ∧ i.2.2.2 = j.2.2.2 := by
  rcases i with ⟨x,q,u,h⟩
  rcases j with ⟨y,p,v,k⟩
  simp only [aligned,Prod.mk.injEq]; tauto

theorem emit_metric (r : ℝ) (d : ℕ) :
    Signals ticks (emit S σ a (d:=d) r) (r^2) := by
  classical
  refine ⟨sq_nonneg _,?_⟩
  intro i j b c
  have ht := orthogonal S σ i.2.2.2 j.2.2.2
  rw [Fintype.sum_bool] at ht
  simp only [Surface.metric,ticks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    emit,ite_true,Bool.false_eq_true,ite_false,zero_dotProduct,zero_add,add_zero,
    Fintype.sum_bool,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,spur_dot,gate_eq,aligned_eq a i j b c]
  by_cases ha : aligned a i j b c
  · by_cases he : i.2.2.2 = j.2.2.2 <;>
      simp only [ha,he,ite_true,ite_false,true_and,Bool.true_eq_false,
        mul_zero,zero_add,add_zero] at ht ⊢ <;>
      linarith only [congrArg (fun z : ℝ => z*r^2) ht]
  simp [ha]

end Flash
end Fold


end Dimer
end Mol
end Plaquette
