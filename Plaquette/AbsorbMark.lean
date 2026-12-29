module

public import Plaquette.ParityTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quadratic form comparison absorbs sign variables of arbitrarily large fixed radius once g is small. No upper bound on the total size of the box is used. -/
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


theorem trace_order {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H K E : Sq κ} (hh : H.IsSymm) (hk : K.IsSymm) (he : E.IsSymm) (hβ : 0 ≤ β)
    (ho : ∀ x, x ⬝ᵥ ((H-K) *ᵥ x) ≤ x ⬝ᵥ (E *ᵥ x)) :
    (exp ((-β) • K)).trace ≤ (exp ((-β) • (H-E))).trace := by
  rw [← one_mul (exp ((-β) • (H-E))).trace,← Real.exp_zero]
  refine Gibbs.endpoint (hk.smul _) ((hh.sub he).smul _) ?_
  have hu := Gibbs.mono (hk.smul (-β)) ho
  rw [map_sub] at hu
  rw [map_sub,map_smul,map_smul,map_sub,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hu hβ]

namespace Physical
variable [Nonempty (Labels n r m)] {R : ℝ}

theorem paid {B : Sq (Labels n r m)} (hB : Bound B 1)
    (h : Physical C q U d g lam μ) (hl : Local.Matches l U d)
    (hβ : 0 ≤ β) (hr : 1 < R)
    (hs : 8 * price R * outerBudget m q g lam ≤ Local.gap/8)
    (s A : Finset (Bond n)) (w : LinkField n) (hw : ∀ e ∈ A, ‖w e‖ ≤ R) :
    let b := contact r m q g lam (Local.mu l.X l.Y - μ)
    let d₁ := Fintype.card (Face r m) * debit β b
    ‖C.colored s A β B w‖ ≤ 2 * (Real.exp ((vertices A).card*d₁) *
      (exp ((-β) • C.base s)).trace) := by
  intro b d₁
  let E := reserve r m l U d (vertices A)
  have ho (x : Labels n r m → ℝ) :
      x ⬝ᵥ ((C.base s - real (C.dressed s A w)) *ᵥ x) ≤ x ⬝ᵥ (E *ᵥ x) := by
    refine (C.loss_cost s (fun f => (h.lines s f).bound) (outer_nonneg _ _ _ _) hr hw x).trans ?_
    rw [h.parity]
    exact (mul_le_mul_of_nonneg_right hs (sum_nonneg (fun _ _ => pair_nn _ _ _))).trans
      (reserve_covers hl A x)
  have hv := C.dressed_symm s A w
  have he : E.IsSymm := reserve_sym _ _ _ _ _ _
  refine (majorize_test β hv hB).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (trace_order (C.base_symm s) (real_symmetric hv) he hβ ho).trans ?_
  refine Gibbs.endpoint (((C.base_symm s).sub he).smul _) ((C.base_symm s).smul _) ?_
  have hd := reserve_cost hl hβ (h.lines s) (h.unpack s) (C.base_symm s) (vertices A)
  rw [← smul_sub,sub_right_comm,sub_self,zero_sub,smul_neg,← neg_smul,neg_neg,
    map_smul,smul_eq_mul]
  exact hd

end Physical
end Odd
end Plaquette
