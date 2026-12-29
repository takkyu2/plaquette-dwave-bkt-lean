module

public import Plaquette.FlashBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Odd fields on one or both molecules, uniformly bounded with a local heat-commutator estimate. -/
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

abbrev Mark := Bool × Bool × Bool
abbrev Slot (I : Type) := I × Mark

def tone (v : Station ι) (m : Mark) (b : Bool) :=
  ∑ i, mix S σ m.2.2 i • signal (v i) (.inl (duet m.2.1 b)) m.1

def sourceAt (v : I → Station ι) (j : Slot I) := active (tone S σ (v j.1) j.2)

theorem tone_grade (v : I → Station ι) (j : Slot I) :
    OddD (Mirror.parity ι) (sourceAt S σ v j) := by
  intro b u
  cases u
  · change Grade _ (0:Op ι) _
    simp [Grade]
  simp only [sourceAt,active,ite_true,tone]
  exact Grade.sum fun _ _ => (signal_grade ..).scale _

theorem decompose (v : Station ι) (m : Mark) (b : Bool) :
    tone S σ v m b = ∑ h, (basis S σ m.2.2 h * root S h / 2) •
      merge v h (.inl (duet m.2.1 b)) m.1 := by
  simp only [tone,mix,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_bool]
  simp only [merge,ite_true,Bool.false_eq_true,ite_false,mul_one,smul_add,smul_smul,add_comm]

def pulse (x : Grid n d) (i : Bool) (m : Mark) (b : Bool) :=
  port (x,i) (.inl (duet m.2.1 b)) m.1

theorem on_grid (x : Grid n d) (m : Mark) (b : Bool) :
    tone S σ (stage x) m b = ∑ i, mix S σ m.2.2 i • pulse x i m b := by
  simp only [tone,signal_eq]
  rfl

theorem pulse_eq (x : Grid n d) (i : Bool) (m : Mark) (b : Bool) :
    pulse x i m b = stem (seat (x,i)) m.1 m.2.1 b := by
  rw [stem,sprig,seat_field]; rfl

theorem tone_cost (x : Grid n d) (m : Mark) (b : Bool) :
    BoundedTag (tone S σ (stage x) m b) := by
  rw [on_grid]
  change ‖(∑ i, mix S σ m.2.2 i • pulse x i m b)‖ ≤ 2
  apply le_trans (norm_sum_le _ _)
  refine le_trans (sum_le_sum (g:=fun i => |mix S σ m.2.2 i| * 2) (fun i _ => ?_)) ?_
  · rw [pulse_eq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (stem_cost ..) (abs_nonneg _)
  rw [← Finset.sum_mul]
  linarith only [mix_one S σ m.2.2]

theorem tone_slip (hd : 0 < d) (hg : 0 ≤ g) (hi : g ≤ 1) (hu : δ ≤ 1/20000)
    (x : Grid n d) (m : Mark) (b : Bool) :
    Slip ((S.transfer hd).total g) (tone S σ (stage x) m b) δ (80000*δ) := by
  intro t ht ht'
  rw [on_grid,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  simp only [pulse_eq,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  have hh (i : Bool) := (fields_slip (S.transfer hd) hg hi hu (x,i) m.1 m.2.1 b t ht ht').smul
    (mix S σ m.2.2 i)
  apply (Estimate.many (d:=univ) (fun i _ => hh i)).mono
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (ht.trans ht')) (mix_one ..)

end Flash
end Fold


end Dimer
end Mol
end Plaquette
