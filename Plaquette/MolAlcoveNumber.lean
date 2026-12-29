module

public import Plaquette.MolAlcovePeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Read back the full local electron count, including the high-space contribution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

variable (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

theorem number_cost : Bound (ambient v f numberOp) 14 := by
  rw [ambient,AlgHom.comp_apply]
  apply f.bound
  rw [Seam.tally_number]
  have hv (i : Fock ι) : (Seam.tally v i:ℝ) ≤ 14 := by
    unfold Seam.tally
    push_cast
    refine (sum_le_card_nsmul _ _ (1:ℝ) (by intros; split <;> norm_num)).trans ?_
    norm_num [Orb]
  constructor <;> intro i <;> simpa [diagonal_apply,apply_ite (abs : ℝ → ℝ)] using hv i

theorem split_number (l : Levels) :
    numberOp = (6:ℝ) • peg l false false + (8:ℝ) • peg l true true +
      high l * numberOp * high l := by
  have hn : numberOp * low l =
      (6:ℝ) • peg l false false + (8:ℝ) • peg l true true := by
    rw [low,mul_add,mul_vecMulVec,mul_vecMulVec,s_charge,b_charge,smul_vecMulVec,smul_vecMulVec]
    rfl
  have hc := bracket (high_shift l)
  rw [zero_smul,add_zero] at hc
  rw [← hn,← hc,mul_assoc,(high_proj l).idem,← mul_add,high,add_sub_cancel,mul_one]

theorem numbers [Nonempty τ] {K P : Sq τ} (hs : State K P) (l : Levels) :
    let ω := mean K P
    let N := ω (ambient v f numberOp)
    let R := ω (ambient v f (high l))
    N ≤ 6 + 2 * ω (ambient v f (peg l true true)) + 14*R ∧
    8 - 2 * ω (ambient v f (peg l false false)) - 22*R ≤ N := by
  have hi := ambient_high v f l
  have hq := positive hs hi.nonneg
  have h₁ := upper hs (number_cost v f) (ambient v f (high l))
  have h₂ := upper hs (number_cost v f).neg (ambient v f (high l))
  rw [hi.square,hi.symm.eq] at h₁
  rw [hi.square,hi.symm.eq,mul_neg,neg_mul,map_neg] at h₂
  have hu : high l + (peg l false false + peg l true true) = 1 := by
    change 1-low l+low l=1
    rw [sub_add_cancel]
  have he := congrArg (fun X => mean K P (ambient v f X)) hu
  simp only [map_add,map_one,mean_one hs] at he
  have hh := congrArg (fun X => mean K P (ambient v f X)) (split_number l)
  simp only [map_add,map_smul,map_mul,smul_eq_mul] at hh
  constructor <;> linarith only [hh,he,h₁,h₂,hq]

end Alcove
end Mol
end Plaquette
