module

public import Plaquette.CrystalCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic pressure cost of a real (non-unitary) gauge, on the
electronic scale βg². -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette

theorem insertion_cost {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Tensor.Sq ι} {v : ι → ℝ} {p b : ℝ}
    (hA : A.IsSymm) (hB : Bound B 1) (hs : Shift v B p)
    (hc : (exp (A + cost v A)).trace ≤ Real.exp b * (exp A).trace) :
    |(exp A * B).trace / (exp A).trace| ≤ Real.exp (b+p) := by
  have hz := exp_trace_pos hA
  have h := abs_insertion hB zero_le_one (tilt v A)
  rw [hs.tilt_trace_insert,symm_tilt hA,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have h' := h.trans hc
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h'
  rw [abs_div,abs_of_pos hz,div_le_iff₀ hz,add_comm,Real.exp_add,mul_assoc]
  exact h'

variable {n : ℕ}

theorem full_cost {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) (v : Site n → ℝ) :
    cost (charge (field v)) (H c n) =
      ∑ e : Bond n, (Real.cosh (v (tip e) - v e.1) - 1) • both (transfer c e) := by
  have hs : Shift (charge (field v)) (∑ x, onsite c x) 0 :=
    Shift.sum fun x _ => onsite_shift c v x
  rw [H,cost_add,hs.cost_zero,zero_add,cost_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [both,cost_add,cost_transpose,(transfer_shift c v e).cost_eq,transpose_smul,smul_add]

namespace Square
set_option synthInstance.maxSize 4096
variable {r m q : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}

def pCost (r m q : ℕ) (g lam h β : ℝ) := payment β (contact r m q g lam h) / 65536

theorem pCost_nonneg (hβ : 0 ≤ β) (r m q : ℕ) (g lam h : ℝ) :
    0 ≤ pCost r m q g lam h β := div_nonneg (payment_nonneg hβ _) (by norm_num)

theorem gauge_pressure (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (r m q : ℕ) (g lam μ : ℝ) (v : Site n → ℝ)
    (hv : ∀ a, |gradient v a| ≤ 1) :
    let c := model r m q U d g lam μ
    let v' := fun s : Sector (Modes n r m) none => charge (field v) s.val
    let A := (-β) • block none (H c n)
    (exp (A + cost v' A)).trace ≤
      Real.exp (energy v * pCost r m q g lam (Local.mu l.X l.Y - μ) β) * (exp A).trace := by
  intro c v' A
  let φ := Amplify.grand (Modes n r m)
  let : Nonempty (Sector (Modes n r m) none) := ⟨∅, Or.inl rfl⟩
  let t (e : Bond n) := (v (tip e) - v e.1)^2 / 65536
  let B (e : Bond n) := (Real.cosh (v (tip e) - v e.1)-1) • physical φ q U d g lam μ e
  have ht (e : Bond n) : 0 ≤ t e := by unfold t; positivity
  have ht' (e : Bond n) : t e ≤ 1 := by
    have he : |v (tip e)-v e.1| ≤ 1 := hv (e,false)
    unfold t
    nlinarith [sq_abs (v (tip e)-v e.1),abs_nonneg (v (tip e)-v e.1)]
  have hb (e : Bond n) :
      Across φ e (B e) (t e * available m q g lam) := by
    refine ((physical_across φ q U d g lam μ e).smul _).mono ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    refine (mul_le_mul_of_nonneg_right (cosh_loss (hv (e,false)))
      (mul_nonneg (by norm_num) (half_nonneg _ _ _ _))).trans_eq ?_
    change (v (tip e)-v e.1)^2 * _ = _
    unfold t available
    ring
  have he : cost v' (block none (H c n)) = ∑ e, B e := by
    change φ.op (cost (charge (field v)) (H c n)) = _
    rw [full_cost,map_sum]
    exact sum_congr rfl fun e _ => map_smul φ.op _ _
  have hs : (∑ e, B e).IsSymm := by
    rw [← he]
    exact cost_symm (block_symm none (H_symm c n)) _
  have hh := compare_pressure φ h hβ μ hb ht ht' hs
  dsimp only at hh
  have he' : (∑ e, t e) ≤ energy v / 65536 := by
    simp only [t,← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [energy,Fintype.sum_prod_type (fun a : Arc n => gradient v a ^ 2)]
    exact sum_le_sum fun e _ => single_le_sum (f := fun b => gradient v (e,b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ false)
  unfold A
  rw [cost_smul,he,← smul_add]
  refine hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (exp_trace_pos ((block_symm none (H_symm c n)).smul _)).le)
  exact (mul_le_mul_of_nonneg_right he' (payment_nonneg hβ _)).trans_eq (by rw [pCost]; ring)

end Square
end Plaquette
