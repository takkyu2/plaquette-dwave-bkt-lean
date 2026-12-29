module

public import Plaquette.MolReserveDebit
public import Plaquette.AbsorbMark
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The marked trace is charged only on the endpoints of marked edges. -/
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

namespace Physical

theorem on_limit (h : Physical C l U d b₀) (s : Finset (Bond n)) (e : Bond n) :
    Bound (C.on s e) b₀ := by
  have ht : |tag s e| = 1 := by unfold tag;split <;> norm_num
  exact ((h.travel e).smul (tag s e)).mono (by rw [ht,one_mul])

variable [Nonempty (Labels n r m)] {R : ℝ}

theorem paid {B : Sq (Labels n r m)} (hB : Bound B 1)
    (h : Physical C l U d b₀) (hl : Mol.Matches l U d)
    (hβ : 0 ≤ β) (hr : 1 < R)
    (hs : 8 * price R * b₀ ≤ Mol.gap/8)
    (s A : Finset (Bond n)) (w : LinkField n) (hw : ∀ e ∈ A, ‖w e‖ ≤ R) :
    let d₁ := Fintype.card (Face r m) * debit β b₀
    ‖C.colored s A β B w‖ ≤ 2 * (Real.exp ((vertices A).card*d₁) *
      (exp ((-β) • C.base s)).trace) := by
  intro d₁
  let E := reserve r m l U d (vertices A)
  have ho (x : Labels n r m → ℝ) :
      x ⬝ᵥ ((C.base s - real (C.dressed s A w)) *ᵥ x) ≤ x ⬝ᵥ (E *ᵥ x) := by
    refine (C.loss_cost s (h.on_limit s) h.pos hr hw x).trans ?_
    rw [h.parity]
    exact (mul_le_mul_of_nonneg_right hs (sum_nonneg (fun _ _ => pair_nn _ _ _))).trans
      (reserve_covers hl A x)
  have hv := C.dressed_symm s A w
  have he : E.IsSymm := reserve_sym _ _ _ _ _ _
  refine (majorize_test β hv hB).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (trace_order (C.base_symm s) (real_symmetric hv) he hβ ho).trans ?_
  refine Gibbs.endpoint (((C.base_symm s).sub he).smul _) ((C.base_symm s).smul _) ?_
  have hd := h.reserve_cost hl hβ s (vertices A)
  rw [← smul_sub,sub_right_comm,sub_self,zero_sub,smul_neg,← neg_smul,neg_neg,
    map_smul,smul_eq_mul]
  exact hd

end Physical

end Seam
end Mol
end Plaquette
