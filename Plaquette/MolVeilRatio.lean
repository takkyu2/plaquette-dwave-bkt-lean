module

public import Plaquette.MolVeilAngle
public import Plaquette.MolOddRatio
public import Plaquette.VeilRatio
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform error after discarding the long odd components. -/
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

open Flux Harmonic
variable {P : Cellar.Wire.Tuning} {c₀ : ℝ}

open Veil
theorem cut_ratio (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b cap)
    (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b)
    (n : ℕ) (j : Winding) (B : Sq (RealIndex n r m)) (hB : Test B) (p : AnglesR)
    (hp : placed (hub P r m c₀) none β B p) :
    let c := hub P r m c₀
    |Harmonic.joint c none β B j / emptyW c none β n 0 -
      cutRecord c n β B j / Z none (H c n) β / emptyW c none β n 0| ≤
      prefactor (Harmonic.bare c β) * Veil.loss n := by
  intro c
  have hk : valid (Mode n (Molecule.Orb r m)) none := fun _ he => by contradiction
  have hl' := loss_pos n
  have hr : ∀ t : AnglesR, ‖∑' k, residual c n β B (0 + irot t) k‖ ≤
      Veil.loss n * (2 * (2 * Real.exp (32*Real.pi*Harmonic.bare c β) * Z none (H c n) β)) := by
    intro t
    let u : AnglesR := fun i => 2*t i
    rw [zero_add]
    simp only [residual,angles_irot,sub_mul,one_mul]
    refine ((spectrum c n β B (traceField (inR u))).loss
      (baseZ_pos c n none β hk u).le ?_).trans ?_
    · intro A
      rw [mob_twist c n β B hp]
      exact run_any n B hB h₀ hg' hβ hb cap_pos cap_lt.le _ _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (real_cover c n none β hk hβ u) (by norm_num)) hl'
  have he := (residual_series c n β B).estimate 0 j hr
  rw [phase_zero,Complex.zero_re,Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  rw [abs_sub_comm,Harmonic.joint,← sub_div,← sub_div]
  apply center_mix _ hl' (Z_pos c hk β) (center_bound c none β hk hβ)
  linarith only [he]

end Seam
end Mol
end Plaquette
