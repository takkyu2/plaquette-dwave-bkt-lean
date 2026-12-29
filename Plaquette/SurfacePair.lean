module

public import Plaquette.Quartet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! An interval-averaged pair on the physical cut is the product of two linear annihilators on the space of histories. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ : Type} [Fintype κ] [DecidableEq κ]


abbrev Signal (C α : Type) := α → C → ℝ

def linear (l : List α) (n : ℕ) (f : Signal C α) :=
  remove (fun u => Real.sqrt (dt n) • f u) (subdivide n l)

def pairOp (l : List α) (n : ℕ) (f : Bool → Signal C α) :=
  linear l n (f false) * linear l n (f true)

def Coupled (a : Slice C κ α) (f : Bool → Signal C α) (X : Duo κ α) :=
  ∀ q u, ∑ c, f q u c • a.pass u c = X q u

omit [DecidableEq C] in
theorem metric_scale (l : List α) {n : ℕ} (hn : 0 < n) (f h : Signal C α) :
    metric (subdivide n l) (fun u => Real.sqrt (dt n) • f u)
      (fun u => Real.sqrt (dt n) • h u) = metric l f h := by
  induction l with
  | nil => simp [metric,subdivide]
  | cons u l ih =>
    rw [metric,subdivide,List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc (Real.sqrt _),← sq,Real.sq_sqrt (by unfold dt; positivity),← mul_assoc,
      show (n:ℝ)*dt n = 1 from mul_inv_cancel₀ (by positivity),one_mul]
    exact congrArg ((f u ⬝ᵥ h u) + ·) ih

theorem linear_pair (l : List α) {n : ℕ} (hn : 0 < n) (f h : Signal C α) :
    anti (linear l n f) (linear l n h)ᵀ = metric l f h • (1:Sq (Paths C (subdivide n l))) := by
  rw [linear,linear,remove_pair,metric_scale l hn]

namespace Coupled
variable {a : Slice C κ α} {f : Bool → Signal C α} {X : Duo κ α} (h : Coupled a f X)
include h

omit [DecidableEq C] [Fintype κ] in
theorem scale (n : ℕ) (q : Bool) (u : α) :
    ∑ c, (Real.sqrt (dt n) • f q u) c • (a.dilute (dt n)).pass u c = dt n • X q u := by
  rw [← h q u,Finset.smul_sum]
  exact sum_congr rfl fun c _ => by
    rw [Pi.smul_apply,Slice.dilute,smul_eq_mul,smul_smul,smul_smul,mul_right_comm,
      ← sq,Real.sq_sqrt (by unfold dt; positivity)]

theorem first (l : List α) (n : ℕ) (Y : Duo κ α) :
    pairOp l n f *ᵥ a.singleV l Y n = a.doubleV l X Y n := by
  let R := a.dilute (dt n)
  let A := markScale (four X Y) (dt n)
  have h₀ := Slice.vector_first R Fin.val A (fun u => Real.sqrt (dt n) • f false u)
    0 (h.scale n false) (subdivide n l) (insert 1 back) (by decide)
  have h₁ := Slice.vector_first R Fin.val A (fun u => Real.sqrt (dt n) • f true u)
    1 (h.scale n true) (subdivide n l) back (by decide)
  rw [pairOp,← mulVec_mulVec,← a.back_v l X Y n,Slice.doubleV,Slice.coefficient,
    Slice.coefficient,all_labels]
  exact (congrArg (linear l n (f false) *ᵥ ·) h₁).trans h₀

theorem single (l : List α) (n : ℕ) :
    pairOp l n f *ᵥ a.vacuum l n = a.singleV l X n := by
  let R := a.dilute (dt n)
  let A := markScale (four X 0) (dt n)
  have h₀ := Slice.vector_first R Fin.val A (fun u => Real.sqrt (dt n) • f false u)
    0 (h.scale n false) (subdivide n l) {1} (by decide)
  have h₁ := Slice.vector_first R Fin.val A (fun u => Real.sqrt (dt n) • f true u)
    1 (h.scale n true) (subdivide n l) ∅ (by decide)
  rw [pairOp,← mulVec_mulVec,← a.empty_v l n (four X 0)]
  exact (congrArg (linear l n (f false) *ᵥ ·) h₁).trans h₀

end Coupled

end Surface
end Plaquette
