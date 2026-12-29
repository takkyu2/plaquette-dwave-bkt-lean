module

public import Plaquette.FlashKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The sign of a local pair under reflection and the normalization of its quadratic form. -/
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

def liftCell (f : I → J) (i : Slot I) : Slot J := (f i.1,i.2)
def coeff (f : I → ℝ) (i : Slot I) := f i.1 * chargeWeight S σ i.2

theorem coeff_add (f h : I → ℝ) : coeff S σ (f+h) = coeff S σ f + coeff S σ h := by
  funext i; simp [coeff,add_mul]

theorem coeff_sub (f h : I → ℝ) : coeff S σ (f-h) = coeff S σ f - coeff S σ h := by
  funext i; simp [coeff,sub_mul]

theorem coeff_shift [Fintype I] [Fintype J] {f : I → J} {w : I → ℝ} {h : J → ℝ}
    (hs : SameSum f h w) :
    SameSum (liftCell f) (coeff S σ h) (coeff S σ w) := by
  intro F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [coeff,liftCell,mul_assoc,← Finset.mul_sum]
  exact hs _

def spin (f : Bool → I → J) (b : Bool) (i : Slot I) : Slot J :=
  (f b i.1,xor b i.2.1,i.2.2)

theorem divide_slot [Fintype I] [Fintype J] {f : Bool → I → J} (h : Divides f) :
    Divides (spin f) := by
  intro F
  rw [Fintype.sum_prod_type,h,sum_add_distrib,sum_add_distrib,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  simp only [Fintype.sum_prod_type,spin,Bool.true_xor,Fintype.sum_bool,
    Bool.not_true,Bool.not_false]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm]

theorem coeff_spin (f : Bool → I → J) (w : J → ℝ)
    (b : Bool) (i : Slot I) : coeff S σ w (spin f b i) =
      Local.polarity b * chargesAt (coeff S σ (w ∘ f false)) (coeff S σ (w ∘ f true)) b i := by
  cases b <;> cases e : i.2.1 <;>
    simp [coeff,spin,Local.polarity,chargeWeight,Mol.polarity,e,chargesAt,neg_div]

def measured (H : Op (Sites n d)) (β δ : ℝ) (w : Grid n d → ℝ) :=
  ∑ i : Slot (Grid n d), ∑ j : Slot (Grid n d), coeff S σ w i * coeff S σ w j *
    quartet (runs H β δ) ticks (sourceAt S σ stage i) (sourceAt S σ stage j)

def Q (hd : 0 < d) (g β δ : ℝ) := Time.formOf (kernel S σ hd g β δ)

theorem normalized (hd : 0 < d) (g β δ : ℝ) (w : Grid n d → ℝ) :
    measured S σ ((S.transfer hd).total g) β δ w / Time.partition ((S.transfer hd).total g) β =
      2 * Q S σ hd g β δ w := by
  rw [measured,sum_cross]
  simp only [Q,kernel,Time.formOf,matrix,coeff,Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  ring

end Flash
end Fold


end Dimer
end Mol
end Plaquette
