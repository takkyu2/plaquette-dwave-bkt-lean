module

public import Plaquette.Phasor
public import Plaquette.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the analytic perturbation of each activated component after
summing the exterior, using local leakage for the symmetric part. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Square
open Net
set_option synthInstance.maxSize 4096

variable {n : ℕ}

theorem scaled_loss (x : Site n) (s : Finset (Bond n)) (e : Bond n) :
    0 ≤ loss x s e / 32768 ∧ loss x s e / 32768 ≤ 1 := by
  have hp := eps_pos n
  have hh := eps_le n
  unfold loss
  split <;> constructor <;> linarith

theorem total_loss (x : Site n) (s : Finset (Bond n)) :
    ∑ e, loss x s e / 32768 ≤ 4 * (s.card + 1 : ℝ) := by
  rw [← Finset.sum_div]
  linarith [loss_sum x s]

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype E]

def changeEdge (c : Cell P I E) (w a : LinkField n) (e : Bond n) :=
  twoWay (block none (transfer c e))
    (w e * Complex.exp (a e) - 1) (w e * Complex.exp (-a e) - 1)

theorem real_delta (c : Cell P I E) (β : ℝ) (w a : LinkField n) :
    symmPart (dbl (delta (edgeGen c none β) w a)) =
      (-β) • ∑ e, changeEdge c w a e := by
  simp only [delta,dbl_sum,even_sum,dbl_add,edgeGen,transpose_smul,dbl_scale,
    ← smul_add,even_scale,← smul_sum,changeEdge,twoWay]

theorem change_symm (c : Cell P I E) (w a : LinkField n) :
    (∑ e, changeEdge c w a e).IsSymm := symm_sum _ _ fun _ => symmPart_symm _

variable {r m q : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}

theorem control_quadratic (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (hp : payment β (contact r m q g lam (Local.mu l.X l.Y - μ)) ≤ 1/4) (n : ℕ) :
    control (model r m q U d g lam μ) n none β := by
  let : Nonempty (Sector (Modes n r m) none) := ⟨∅, Or.inl rfl⟩
  intro x s w a hw ho ha
  let c := model r m q U d g lam μ
  let φ := doubled n r m
  let t (e : Bond n) := loss x s e / 32768
  have hb (e : Bond n) : Across φ e (changeEdge c w a e) (t e * available m q g lam) :=
    twoWay_bound e r m q U d g lam μ (amp hw ho e (a e) (ha e))
      (amp hw ho e (-a e) (by rw [norm_neg]; exact ha e))
  have he := compare_pressure φ h hβ μ hb (fun e => (scaled_loss x s e).1)
    (fun e => (scaled_loss x s e).2) (change_symm c w a)
  rw [physical_gen,dbl_real,real_delta,← smul_add,← doubled_op]
  have hy := op_symm φ (H_symm c n)
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (exp_trace_pos (hy.smul _)).le)
  exact (mul_le_mul (total_loss x s) hp (payment_nonneg hβ _)
    (by positivity)).trans (by linarith)

end Square
end Plaquette
