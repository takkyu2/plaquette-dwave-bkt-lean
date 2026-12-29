module

public import Plaquette.FrostSeries
import Mathlib.Tactic.Ring

/-! Time-reflection parity without choosing a reflection eigenbasis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {y : Duo κ (Tick K m) → Sq κ}
omit [Fintype κ] [DecidableEq κ] in
theorem mode_sum (hy : Tide.Test y) (l : Levels) (δ : ℝ) (u : Fin K) (A : Bool → Sq κ) :
    ∑ a : Fin m, mult l δ a • y (tag u (vec l δ a ∘ Fin.rev) A) =
      ∑ a : Fin m, mult l δ a • y (tag u (vec l δ a) A) := by
  rw [from_modes hy]
  simp only [mass_rev]
  exact (from_modes hy l δ u A id).symm

variable (S : Solid n) (hd : 0 < d)

include hd in
theorem back_ink (δ : ℝ) (x : Grid n d) (u : Fin K) (q k : Bool) (a : Fin m) :
    Tide.back rev (ink S.l δ stage (x,u,q,k,a)) =
      tag u.rev (vec S.l δ a ∘ Fin.rev) (lamp (stage x) (!q) k) := by
  funext b z
  cases z with
  | none => simp [Tide.back,ink,pen,tag,Bins.mark,rev]
  | some p =>
    rcases p with ⟨j,i⟩
    have he : j.rev = u ↔ j = u.rev := Fin.rev_involutive.eq_iff
    simp only [Tide.back,ink,pen,tag,Bins.mark,rev,Option.map_some,he,transpose_smul,
      Function.comp_apply,lamp_stage S hd,ArrayData.strand_tr]

theorem sign_back (b q : Bool) : sign b q = (if b then 1 else -1) * sign b (!q) := by
  cases b <;> cases q <;> simp [sign,Mol.polarity]

include hd in
theorem parity (δ : ℝ) (K m : ℕ) (f : Grid n d → ℝ) (b : Bool) :
    Tide.Parity rev (ink S.l δ stage) (Rose.line (probe S.l δ K m) f b)
      (if b then 1 else -1) := by
  intro y hy
  simp only [Label,Profile,Fintype.sum_prod_type,Finset.smul_sum]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv Fin.rev_involutive.toPerm _ _ fun u => ?_
  have inv : Function.Involutive Bool.not := by intro q; simp
  refine Fintype.sum_equiv inv.toPerm _ _ fun q => sum_congr rfl fun k _ => ?_
  have hs (a : Fin m) (i : Fin K) (p : Bool) :
      Rose.line (probe S.l δ K m) f b (x,i,p,k,a) =
        (sign b p / K * f x) * mult S.l δ a := by
    simp only [Rose.line,probe]; ring
  simp only [Function.Involutive.coe_toPerm,hs,back_ink S hd,mul_smul,← Finset.smul_sum]
  simp only [ink,pen]
  rw [mode_sum hy,sign_back b q,mul_div_assoc,mul_smul]

end Mol.Dimer.Fold.Frost
end Plaquette
