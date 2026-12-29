module

public import Plaquette.FlashExact
public import Plaquette.DimerLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Charge conservation and disjointness relate the transverse product to the physical pair correlation. -/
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

theorem plus_count (x : Grid n d) (i : Bool) : lie (numberAll n d) (dPlus x i) =
    (2:ℝ) • dPlus x i := by
  have h : Shift Seven.total pairD 2 := by
    rw [sum_one,pairD,Seven.pairD,show (2:ℝ)=2*1 by norm_num]
    exact D_shift Fin.val (fun _ _ => rfl)
  rw [dPlus,count_one,lie,bracket h,add_sub_cancel_left,map_smul]

theorem obs_count (x : Grid n d) : lie (numberAll n d) (observable σ x) =
    (2:ℝ) • observable σ x := by
  cases σ
  · rw [observable,lie_smul,lie_add,plus_count,plus_count]
    module
  exact plus_count _ _

theorem plus_off {x y : Grid n d} (hne : x ≠ y) (i j : Bool) :
    Commute (dPlus x i)ᵀ (dPlus y j) := by
  rw [dPlus,dPlus,← Rep.tr]
  exact (apart_raw (show (x,i) ≠ (y,j) from fun h => hne (Prod.mk.inj h).1)).left
    (source_even false) _

theorem obs_off {x y : Grid n d} (hne : x ≠ y) :
    Commute (observable σ x)ᵀ (observable σ y) := by
  cases σ
  · rw [observable,observable,transpose_smul,transpose_add]
    exact (((plus_off hne _ _).add_right (plus_off hne _ _)).add_left
      ((plus_off hne _ _).add_right (plus_off hne _ _))).smul_left _ |>.smul_right _
  exact plus_off hne _ _

theorem no_pair (hd : 0 < d) (g β : ℝ) (x y : Grid n d) :
    (S.transfer hd).avg g β (observable σ x * observable σ y) = 0 := by
  have hs := (S.conserved hd g).smul_left (-β)
  rw [S.tally] at hs
  have he := Lie_U1 hs (obs_count σ x) (obs_count σ y)
  exact eq_zero_of_neg_eq he.symm

theorem physical (hd : 0 < d) (g β : ℝ) {x y : Grid n d} (hne : x ≠ y) :
    Time.state ((S.transfer hd).total g) β (realPart σ x * realPart σ y) / 2 =
      correlation (S.physical d g) β σ x y := by
  let μ := (S.transfer hd).avg g β
  have hl : Law μ := Time.law ((S.transfer hd).total_sym g) β
  have tt := hl.tr (observable σ y * observable σ x)
  have tu := hl.tr (observable σ x * (observable σ y)ᵀ)
  rw [transpose_mul] at tt
  rw [transpose_mul,transpose_transpose,← (obs_off σ hne).eq] at tu
  rw [correlation,← S.physical_avg hd]
  change μ _ / 2 = μ _
  simp only [realPart,add_mul,mul_add,map_add,tt,tu]
  unfold μ
  rw [no_pair,no_pair]
  ring

end Flash
end Fold


end Dimer
end Mol
end Plaquette
