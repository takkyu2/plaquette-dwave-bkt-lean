module

public import Plaquette.VeilAngle
public import Plaquette.OddRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Discarding every current with a large odd component costs exponentially little in each *normalized* joint winding. All estimates are on the Hubbard trace itself. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

open Veil
theorem cut_ratio (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b cap)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b)
    (n : ℕ) (j : Winding) (B : Sq (RealIndex n r m)) (hB : Test B) (p : AnglesR)
    (hp : placed (model r m q U d g lam (Local.potential l U d g γ)) none β B p) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    |Harmonic.joint c none β B j / emptyW c none β n 0 -
      cutRecord c n β B j / Z none (H c n) β / emptyW c none β n 0| ≤
      prefactor (bare c β) * Veil.loss n := by
  intro c
  have hk : valid (Mode n (Square.Orb r m)) none := fun _ he => by contradiction
  have hl' := loss_pos n
  have hr : ∀ t : AnglesR, ‖∑' k, residual c n β B (0 + irot t) k‖ ≤
      Veil.loss n * (2 * (2 * Real.exp (32*Real.pi*bare c β) * Z none (H c n) β)) := by
    intro t
    let u : AnglesR := fun i => 2*t i
    rw [zero_add]
    simp only [residual,angles_irot,sub_mul,one_mul]
    refine ((spectrum c n β B (traceField (inR u))).loss
      (baseZ_pos c n none β hk u).le ?_).trans ?_
    · intro A
      rw [mob_twist c n β B hp]
      exact run_any n B hB hl hlam hγ hg hg' hβ hb cap_pos cap_lt.le _ _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (real_cover c n none β hk hβ u) (by norm_num)) hl'
  have he := (residual_series c n β B).estimate 0 j hr
  rw [phase_zero,Complex.zero_re,Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  rw [abs_sub_comm,Harmonic.joint,← sub_div,← sub_div]
  apply center_mix _ hl' (Z_pos c hk β) (center_bound c none β hk hβ)
  linarith only [he]


end Odd
end Plaquette
