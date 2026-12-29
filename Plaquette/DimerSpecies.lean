module

public import Plaquette.DimerPermutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Pair matrix comparison for the fixed species and their equal-weight average. -/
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


open NormedSpace

theorem state_conjugate (s : Signed κ κ) {H : Sq κ} (hs : s.push H = H) (β : ℝ) (X : Sq κ) :
    Time.state H β (s.push X) = Time.state H β X := by
  have he : s.push (exp ((-β) • H)) = exp ((-β) • H) := by rw [s.push_exp,map_smul,hs]
  change (exp ((-β) • H) * s.push X).trace / _ = (exp ((-β) • H) * X).trace / _
  have hh := s.traceR (exp ((-β) • H) * X)
  rw [map_mul,he] at hh
  rw [hh]

theorem total_square {H : Op (Sites n d)} (β : ℝ) (σ : Option Bool) :
    (∑ x, ∑ y, correlation H β σ x y) =
      Time.state H β ((∑ x, observable σ x) * (∑ y, observable σ y)ᵀ) := by
  simp only [transpose_sum,Finset.sum_mul,Finset.mul_sum,map_sum,correlation]
  exact sum_comm

theorem convexity {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (X Y : Sq κ) :
    μ (((1/2:ℝ) • (X+Y)) * ((1/2:ℝ) • (X+Y))ᵀ) ≤
      (μ (X * Xᵀ) + μ (Y * Yᵀ))/2 := by
  have ht := h.square (Xᵀ-Yᵀ)
  simp only [transpose_sub,transpose_transpose,sub_mul,mul_sub,map_sub] at ht
  simp only [transpose_smul,transpose_add,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,
    map_smul,smul_eq_mul,map_add]
  linarith only [ht]

namespace Solid
variable (S : Solid n)

theorem same_species (g β : ℝ) (x y : Grid n d) :
    correlation (S.physical d g) β (some true) x y =
      correlation (S.physical d g) β (some false) x y := by
  have h := state_conjugate _ (Exchange.invariant S g d) β (dPlus x false * (dPlus y false)ᵀ)
  rw [map_mul,Signed.push_transpose,Exchange.at_pair,Exchange.at_pair] at h
  exact h

theorem averaged_le (hd : 0 < d) (g β : ℝ) (i : Bool) :
    (∑ x, ∑ y, correlation (S.physical d g) β none x y) ≤
      ∑ x, ∑ y, correlation (S.physical d g) β (some i) x y := by
  have ht : (∑ x, ∑ y, correlation (S.physical d g) β (some true) x y) =
      ∑ x, ∑ y, correlation (S.physical d g) β (some false) x y := by simp only [S.same_species]
  rw [total_square,total_square] at ht ⊢
  have hh := convexity (Time.law (S.physical_sym hd g) β)
    (∑ x, dPlus x (n:=n) (d:=d) false) (∑ x, dPlus x (n:=n) (d:=d) true)
  simp only [observable] at ht
  cases i <;> simp only [observable,← Finset.smul_sum,sum_add_distrib] <;>
    linarith only [hh,ht]

end Solid

end Dimer
end Mol
end Plaquette
