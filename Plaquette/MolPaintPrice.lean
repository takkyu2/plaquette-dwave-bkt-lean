module

public import Plaquette.MolPay
public import Plaquette.MolAbsorbMark
public import Plaquette.Leak
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The sign-flip budget follows from the occupation change on one end of a bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

variable {C : Board (Labels n r m) n} {b₀ : ℝ}


def payment (r m : ℕ) (β x : ℝ) :=
  (Fintype.card (Face r m):ℝ) * debit β x + 8*β*x^2/Mol.gap

theorem flip_zero {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : Board κ n) (e : Bond n) :
    (1 - oddAt D.p e.1) * D.v e * (1 - oddAt D.p e.1) = 0 := by
  rw [sub_mul,one_mul,mul_sub,mul_one,oddAt,event]
  ext i j
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,Matrix.zero_apply]
  by_cases he : D.v e i j = 0
  · simp [he]
  rw [D.hop e i j he e.1,ite_eq_left (star_iff.mpr (.inl rfl))]
  cases D.p j e.1 <;> simp [test]

namespace Physical
variable [Nonempty (Labels n r m)] (h : Physical C l U d b₀)
include h

theorem touch (hl : Matches l U d) (hβ : 0 ≤ β) (s : Finset (Bond n)) (e : Bond n) :
    2*β*|Gibbs.avg ((-β) • C.base s) (C.v e)| ≤ payment r m β b₀ := by
  let E := oddAt C.p e.1
  have he : Projection E := event_proj _
  have hs := (C.base_symm s).smul (-β)
  have ha := Gibbs.active_bound hs he (h.travel e) h.pos (flip_zero C e)
  have ht := Gibbs.absorb (show 0 < Mol.gap by norm_num [Mol.gap]) b₀
    (Gibbs.positive hs he.nonneg)
  have hp := mul_le_mul_of_nonneg_left (ha.trans ht) hβ
  have hd : Mol.gap/2 * Gibbs.avg ((-β) • C.base s) E ≤
      Gibbs.avg ((-β) • C.base s) (paycell r m l U d e.1) := by
    rw [← smul_eq_mul,← map_smul]
    refine Gibbs.mono hs fun x => ?_
    simpa [E,h.parity,smul_mulVec,dotProduct_smul] using cell_dominates (r:=r) (m:=m) hl e.1 x
  have hi := (mul_le_mul_of_nonneg_left hd hβ).trans (h.real_cost hl hβ s e.1)
  unfold payment
  simp only [div_eq_mul_inv _ Mol.gap] at hp ⊢
  linarith only [hi,hp]

theorem change_cost (hl : Matches l U d) (hβ : 0 ≤ β) (s : Finset (Bond n)) :
    let p := payment r m β b₀
    (exp ((-β) • C.base s)).trace ≤ Real.exp (s.card*p) * (exp ((-β) • C.base ∅)).trace := by
  intro p
  refine Gibbs.endpoint ((C.base_symm s).smul _) ((C.base_symm ∅).smul _) ?_
  have he : C.base s - C.base ∅ = ∑ f ∈ s, (-2:ℝ) • C.v f := by
    rw [Board.base,Board.base,add_sub_add_left_eq_sub,← sum_sub_distrib]
    refine (sum_subset (subset_univ s) ?_).symm.trans ?_
    · intro f _ hf
      simp [Board.on,tag,hf]
    refine sum_congr rfl fun f hf => ?_
    simp only [Board.on,tag,notMem_empty,ite_false,ite_eq_left hf,← sub_smul]
    norm_num
  rw [← smul_sub,he,smul_sum,map_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun f _ => ?_
  have ht := h.touch hl hβ s f
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  let x := Gibbs.avg ((-β) • C.base s) (C.v f)
  change 2*β*|x| ≤ p at ht
  change -β * (-2 * x) ≤ p
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hβ]

end Physical

end Seam
end Mol
end Plaquette
