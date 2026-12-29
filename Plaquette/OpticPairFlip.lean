module

public import Plaquette.OpticJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Time reversal of the weighted pair and the relative sign of creation and annihilation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

variable {m : ℕ} {H : Sq κ}

omit [Fintype κ] [DecidableEq κ] in
theorem blend_tr (l : Levels) (δ : ℝ) (X : Fin m → Fin m → Sq κ) :
    (blend l δ X)ᵀ = blend l δ (fun i j => (X j.rev i.rev)ᵀ) := by
  simp only [blend,transpose_sum,transpose_smul]
  conv_lhs => rw [sum_comm,← Equiv.sum_comp (Fin.revPerm (n:=m))]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Fin.revPerm (n:=m))]
  refine sum_congr rfl fun j _ => ?_
  change part l δ j.rev i.rev • (X j.rev i.rev)ᵀ = _
  rw [part_flip]

theorem bin_tr [Nonempty κ] (h : H.IsSymm) (δ : ℝ) (A : Bool → Sq κ) (i j : Fin m) :
    (doubleBin H A δ j.rev i.rev)ᵀ =
      -doubleBin H (fun b => (A b)ᵀ) δ i j := by
  have hf : finalTime δ i.rev = before δ i := by rw [← rev_time,Fin.rev_rev]
  have he : (fun b => (soaked H δ A b)ᵀ) = soaked H δ (fun b => (A b)ᵀ) := by
    funext b;exact lone_tr h _ _
  have hh (B : Bool → Sq κ) (T : Sq κ) : (two B B T)ᵀ = -two (fun b => (B b)ᵀ)
        (fun b => (B b)ᵀ) Tᵀ := body_tr B T
  simp only [doubleBin,stripe,frame,transpose_mul,hf,rev_time,hh,he,gapTime,rev_sep,heat_tr,
    h.eq,mul_neg,neg_mul,Matrix.mul_assoc]

end Optic
end Mol
end Plaquette
