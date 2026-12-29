module

public import Plaquette.FlashAnti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Summing the rotated odd boundary sources gives precisely D plus its transpose. -/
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

def chargeWeight (m : Mark) := Mol.polarity m.1 * recovery S σ m.2.2 / 8

def primary (x : Grid n d) (i q k : Bool) :=
  value (pulse x i (q,k,false))

omit [DecidableEq κ] in
theorem product_mix (X Y : Bool → Sq κ) :
    ∑ p, recovery S σ p •
      ((∑ i, mix S σ p i • X i) * (∑ j, mix S σ p j • Y j)) =
    ∑ i, share σ i • (X i * Y i) := by
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul,restore]
  rw [sum_eq_single i]
  · simp
  · intro j _ hne; rw [ite_eq_right (Ne.symm hne),zero_smul]
  · simp

theorem product_field (x : Grid n d) (q k : Bool) :
    ∑ p, recovery S σ p • value (tone S σ (stage x) (q,k,p)) =
    ∑ i, share σ i • primary x i q k := by
  simp only [value,on_grid]
  exact product_mix S σ (fun i => pulse x i (q,k,false) false)
    (fun i => pulse x i (q,k,false) true)

theorem charge_plus (x : Grid n d) (i : Bool) :
    ∑ k, primary x i false k = (8:ℝ) • dPlus x i := by
  rw [Fintype.sum_bool,dPlus,pairD,Seven.Prism.odd_form,map_smul,map_add,map_mul,map_mul,
    smul_smul,show (8:ℝ)*(1/8)=1 by norm_num,one_smul,add_comm]
  rfl

theorem charge_minus (x : Grid n d) (i k : Bool) :
    primary x i true k = -(primary x i false k)ᵀ := by
  have he := pulse_swap (m:=(true,k,false)) (l:=(true,k,false)) (x:=x) (y:=x) (.inr rfl)
    i i false true
  rw [primary,value,he,primary,value,transpose_mul,pulse,pulse,pulse,pulse,
    port_tr,port_tr]
  rfl

def realPart (x : Grid n d) := observable σ x + (observable σ x)ᵀ

theorem real_single (x : Grid n d) (i : Bool) :
    ∑ q, (Mol.polarity q/8) • ∑ k, primary x i q k = dPlus x i + (dPlus x i)ᵀ := by
  rw [Fintype.sum_bool,charge_plus]
  simp only [charge_minus,Finset.sum_neg_distrib,← transpose_sum,charge_plus,transpose_smul,
    Mol.polarity,ite_true,Bool.false_eq_true,ite_false]
  module

theorem exact_field (x : Grid n d) :
    ∑ m, chargeWeight S σ m • value (tone S σ (stage x) m) = realPart σ x := by
  have hc (q k p : Bool) : chargeWeight S σ (q,k,p) = Mol.polarity q/8 * recovery S σ p :=
    by unfold chargeWeight; ring
  simp only [Fintype.sum_prod_type,hc,mul_smul,← Finset.smul_sum,product_field]
  simp only [Finset.smul_sum]
  have hs (q : Bool) : ∑ k, ∑ i, (Mol.polarity q/8) • share σ i • primary x i q k =
     ∑ i, ∑ k, (Mol.polarity q/8) • share σ i • primary x i q k := sum_comm
  simp only [hs]
  rw [sum_comm]
  have hh (i : Bool) :
      ∑ q, ∑ k, (Mol.polarity q/8) • share σ i • primary x i q k =
        share σ i • (dPlus x i + (dPlus x i)ᵀ) := by
    rw [← real_single]
    simp only [Finset.smul_sum,smul_comm (share σ i)]
  simp only [hh]
  rcases σ with _|i
  · simp only [Fintype.sum_bool,realPart,observable,share,transpose_smul,transpose_add]
    module
  cases i <;> simp [share,realPart,observable]

end Flash
end Fold


end Dimer
end Mol
end Plaquette
