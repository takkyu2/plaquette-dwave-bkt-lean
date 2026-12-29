module

public import Plaquette.SillPress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Apply canonical pressure comparison throughout the finite-difference polydisc. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Net
variable {u : ℕ}

theorem standard (h : Matches l U d) (hb : Mild β (contact r m q g lam 0))
    (hn : Enough (model r m q U d g lam (crossAt l)) β n)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    control (model r m q U d g lam (crossAt l)) n (some u) β := by
  let : Nonempty (Sector (Modes n r m) (some u)) := sector_nonempty hk
  intro x s w a hw ho ha
  let c := model r m q U d g lam (crossAt l)
  let t (e : Bond n) := loss x s e / 32768
  have hf (e : Bond n) : Across (doubled n r m) e (changeEdge c w a e) (t e * available m q g lam) :=
    twoWay_bound e r m q U d g lam _ (amp hw ho e (a e) (ha e))
      (amp hw ho e (-a e) (by rw [norm_neg]; exact ha e))
  have hm (e) : ‖actual w a e‖ ≤ 32768 :=
    mixed_cost (amp hw ho e (a e) (ha e)) (amp hw ho e (-a e) (by rw [norm_neg]; exact ha e))
  have he := pressure h hb rfl hn hm hf (fun e => (scaled_loss x s e).1)
    (fun e => (scaled_loss x s e).2) hk hu
  dsimp only at he
  have hh (K X : Sq (Indices n r m)) : cut u (K+X) = cut u K + cut u X := rfl
  rw [smul_add,hh,doubled_op,cut_basic,cut_change] at he
  rw [physical_gen]
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (exp_trace_pos (dbl_symm ((block_symm _ (H_symm _ _)).smul _))).le)
  unfold t
  linarith [total_loss x s]

end Alcove
end Plaquette
