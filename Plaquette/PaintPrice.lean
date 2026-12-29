module

public import Plaquette.PaintCell
public import Plaquette.ReserveDebit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every auxiliary background sign has a cost proportional to the number of changed bonds. Real angles may be arbitrarily large. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}

structure Physical (C : Board (Labels n r m) n) (q : ℕ) (U d g lam μ : ℝ) : Prop where
  parity : C.p = pbit
  core : C.h = center (doubled n r m) q U d g lam μ
  travel : ∀ e, Across (doubled n r m) e (C.v e) (4 * halfBudget m q g lam)

theorem painted_physical (n r m q : ℕ) (U d g lam μ : ℝ) (a : Bool) (t : ℝ) :
    Physical (painted (model r m q U d g lam μ) n a t) q U d g lam μ := by
  refine ⟨rfl,?_,fun e => axis_bound e r m q U d g lam μ a t⟩
  rw [center,doubled_op]; rfl

namespace Physical
variable (h : Physical C q U d g lam μ)
include h

theorem lines (s : Finset (Bond n)) (e : Bond n) :
    Across (doubled n r m) e (C.on s e) (outerBudget m q g lam) := by
  have ht : |tag s e| = 1 := by unfold tag; split <;> norm_num
  refine ((h.travel e).smul (tag s e)).mono ?_
  rw [ht,outerBudget]
  linarith [half_nonneg m q g lam]

theorem unpack (s : Finset (Bond n)) :
    C.base s = center (doubled n r m) q U d g lam μ + ∑ e, C.on s e := by
  rw [Board.base,h.core]

variable [Nonempty (Labels n r m)]
theorem change_cost (hl : Local.Matches l U d) (hβ : 0 ≤ β) (s : Finset (Bond n)) :
    let p := payment β (contact r m q g lam (Local.mu l.X l.Y - μ))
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
  have hc := contact_le r m q g lam (Local.mu l.X l.Y - μ)
  have ht := touch hl hβ (h.lines s) (h.unpack s) (C.base_symm s) (h.travel f)
    (by norm_num : 0 ≤ (1/2:ℝ)) (by
      unfold outerBudget at hc
      linarith [half_nonneg m q g lam])
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  let x := Gibbs.avg ((-β) • C.base s) (C.v f)
  change β * |x| ≤ (1/2) * p at ht
  change -β * (-2 * x) ≤ p
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hβ]

end Physical
end Odd
end Plaquette
