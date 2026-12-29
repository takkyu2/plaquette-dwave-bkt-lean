module

public import Plaquette.WakeBoard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The pressure derivative bound on the grand-canonical torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Square Alcove
set_option synthInstance.maxSize 4096
variable {r m q u : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

theorem grand (hl : Local.Matches l U d) (hβ : 0 ≤ β)
    (hb : payment β (contact r m q g lam (Local.mu l.X l.Y - μ)) ≤ 1/4)
    (hc : c = model r m q U d g lam μ) (n : ℕ) :
    Quiet c n none β := by
  let : Nonempty (RealIndex n r m) := ⟨∅,Or.inl rfl⟩
  intro θ w a x s hp h
  rw [physical,physical]
  let φ := doubled n r m
  let Y := board c w (θ+a)
  let X := board c 1 θ
  let B := fun e => changeEdge c w (θ+a) e - changeEdge c 1 θ e
  have hy : Y.IsSymm := board_symm ..
  have hx : X.IsSymm := board_symm ..
  have hv := corrected φ U d μ (t:=fun _ => 1) (fun e => h.entire hp e hc) (fun _ => le_rfl)
  have hw := assembled hc w (θ+a)
  refine Gibbs.endpoint (hy.smul _) (hx.smul _) ?_
  have he : (-β) • Y - (-β) • X = (-β) • ∑ e, B e := by
    rw [show Y = X + ∑ e, B e from board_eq c w (θ+a) θ,smul_add,add_sub_cancel_left]
  let ω := Gibbs.avg ((-β) • Y)
  rw [he,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  refine le_trans (b:=∑ e, loss x s e / 32768 * (1/4)) (sum_le_sum fun e _ => ?_) ?_
  · have hs := (scaled_loss x s e).1
    have ht := Square.touch hl hβ hv hw hy (h.difference hp e hc) hs
      (mul_le_mul_of_nonneg_left ((upper_budget _ _ _ _).trans (contact_le _ _ _ _ _ _)) hs)
    exact (show -β * ω (B e) ≤ β * |ω (B e)| by
      rw [neg_mul,← mul_neg];exact mul_le_mul_of_nonneg_left (neg_le_abs _) hβ).trans
        (ht.trans (mul_le_mul_of_nonneg_left hb hs))
  rw [← Finset.sum_mul]
  linarith [total_loss x s]

end Wake
end Plaquette
