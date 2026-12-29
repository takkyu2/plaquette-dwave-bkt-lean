module

public import Plaquette.DeleteCar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Real scalar matrices act on vector-valued history weights by finite summation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {ι κ H : Type} [Fintype H] [Fintype κ] [DecidableEq κ]

def applyM (A : Sq H) (X : H → Sq κ) (h : H) := ∑ k, A h k • X k

omit [Fintype κ] [DecidableEq κ] in
theorem voice_add (A : Sq H) (X Y : H → Sq κ) (h : H) :
    applyM A (fun k => X k + Y k) h = applyM A X h + applyM A Y h := by
  simp [applyM,smul_add,sum_add_distrib]

omit [Fintype κ] [DecidableEq κ] in
theorem voice_sum (A : Sq H) (X : ι → H → Sq κ) (s : Finset ι) (h : H) :
    applyM A (fun k => ∑ i ∈ s, X i k) h = ∑ i ∈ s, applyM A (X i) h := by
  simp only [applyM,Finset.smul_sum]; rw [sum_comm]

omit [Fintype κ] [DecidableEq κ] in
theorem voice_scale (A : Sq H) (X : H → Sq κ) (r : ℝ) (h : H) :
    applyM A (fun k => r • X k) h = r • applyM A X h := by
  simp only [applyM,Finset.smul_sum,smul_comm r]

omit [DecidableEq κ] in
theorem voice_mul (A : Sq H) (X : H → Sq κ) (B : Sq κ) (h : H) :
    applyM A (fun k => B * X k) h = B * applyM A X h := by
  simp only [applyM,Finset.mul_sum,Matrix.mul_smul]

variable {C α : Type} [Fintype C] [DecidableEq C]

omit [Fintype κ] [DecidableEq κ] in
theorem voice_stamp (l : List α) (f : α → C → ℝ) (X : Paths C l → Sq κ) (h : Paths C l) :
    applyM (remove f l) (fun k => stamp l k • X k) h =
      -(stamp l h • applyM (remove f l) X h) := by
  have he (k : Paths C l) : remove f l h k * stamp l k = -(stamp l h * remove f l h k) := by
    have hh := congrFun (congrFun (remove_parity f l) h) k
    rw [parityList,diagonal_mul,Matrix.neg_apply,mul_diagonal] at hh
    rw [hh,neg_neg]
  simp only [applyM,Finset.smul_sum,smul_smul,he,neg_smul,Finset.sum_neg_distrib]

omit [Fintype κ] [DecidableEq κ] in
theorem voice_cons (l : List α) (u : α) (f : α → C → ℝ)
    (X : Paths C (u::l) → Sq κ) (s : Fock C) (h : Paths C l) :
    applyM (remove f (u::l)) X (s,h) =
      stamp l h • (∑ t, takeSlot (f u) s t • X (t,h)) +
        applyM (remove f l) (fun k => X (s,k)) h := by
  rw [applyM,remove]
  change ∑ z : Fock C × Paths C l, _ • X z = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.add_apply,kronecker_apply,parityList,diagonal_apply,Matrix.one_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,one_mul,add_smul,ite_smul,zero_smul,sum_add_distrib]
  simp [applyM,Finset.smul_sum,smul_smul,mul_comm]

end Surface
end Plaquette
