module

public import Plaquette.CutWall
public import Plaquette.DimerCondense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The signed weights of the four-point function and their boundary norm. -/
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


abbrev Label (I : Type) (N m : ℕ) := I × Fin N × Profile m
def raiseLabel (f : I → J) (i : Label I N m) : Label J N m := (f i.1,i.2)

def pencil (l : Levels) (δ : ℝ) (f : I → ℝ) (i : Label I N m) :=
  f i.1 * (slope l δ i.2.2 / N)

theorem pencil_add (l : Levels) (δ : ℝ) (f h : I → ℝ) :
    pencil (N:=N) (m:=m) l δ (f+h) = pencil l δ f + pencil l δ h := by
  funext i; simp [pencil,add_mul]

theorem pencil_sub (l : Levels) (δ : ℝ) (f h : I → ℝ) :
    pencil (N:=N) (m:=m) l δ (f-h) = pencil l δ f - pencil l δ h := by
  funext i; simp [pencil,sub_mul]

variable [Fintype I] [Fintype J]

theorem pencil_shift (l : Levels) (δ : ℝ) {f : I → J} {w : I → ℝ} {h : J → ℝ}
    (hs : SameSum f h w) :
    SameSum (raiseLabel (N:=N) (m:=m) f) (pencil l δ h) (pencil l δ w) := by
  intro F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [pencil,raiseLabel,mul_assoc,← Finset.mul_sum]
  exact hs _

theorem pencil_cost (l : Levels) (hN : 0 < N) (m : ℕ) (δ ξ ζ g : ℝ) (w : I → ℝ) :
    ∑ i : Label I N m, pencil l δ w i ^ 2 * Optic.metric δ ξ ζ g ^ 2 =
      toll l m N δ ξ ζ g * (∑ i, w i ^ 2) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pencil,mul_pow,div_pow,← Finset.sum_mul,← Finset.mul_sum,← sum_div,
    slope_sq,toll,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  field_simp

def twirl (f : Bool → I → J) (b : Bool) (i : Label I N m) : Label J N m :=
  (f b i.1,i.2.1,xor b i.2.2.1,i.2.2.2)

theorem divide_label {f : Bool → I → J} (h : Divides f) : Divides (twirl (N:=N) (m:=m) f) := by
  intro F
  rw [Fintype.sum_prod_type,h,sum_add_distrib,sum_add_distrib,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · simp [twirl]
  simp only [Fintype.sum_prod_type,twirl,Bool.true_xor,Fintype.sum_bool,
    Bool.not_true,Bool.not_false]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [add_comm]

omit [Fintype I] [Fintype J] in
theorem pencil_twirl (l : Levels) (δ : ℝ) (f : Bool → I → J) (w : J → ℝ)
    (b : Bool) (i : Label I N m) : pencil l δ w (twirl f b i) =
      Local.polarity b * chargesAt (pencil l δ (w ∘ f false)) (pencil l δ (w ∘ f true)) b i := by
  cases b <;> cases e : i.2.2.1 <;>
    simp [pencil,twirl,Local.polarity,Bins.slope,Mol.polarity,e,chargesAt,neg_div]

end Fold


end Dimer
end Mol
end Plaquette
