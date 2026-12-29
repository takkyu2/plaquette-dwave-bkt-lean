module

public import Plaquette.MolStablePair
public import Plaquette.PairDefect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Sign flip at either seam in the complex two-angle numerator. -/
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

theorem parts (x y : ℂ) (M : ℝ)
    (he : ∀ z : ℂ, |z.re|+|z.im|=1 → ‖(↑(2*(z*x).re):ℂ) - ↑(2*(z*y).re)‖ ≤ M) :
    ‖x-y‖ ≤ M := by
  have hr := he 1 (by simp)
  have hi := he Complex.I (by simp)
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),← Complex.sub_re,← mul_sub,one_mul] at hr hi
  rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,abs_neg] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem run_gap (n : ℕ) (B : Sq (RealIndex n r m)) (hB : Test B)
    (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b τ)
    (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) (t : AnglesR) :
    let c := hub P r m c₀
    ‖run c n β t (Odd.rim n a) B - run c n β t ∅ B‖ ≤ 4 * τ^side n * baseZ c n none β t := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have h := pan_physical h₀ n t
  refine parts _ _ _ fun z hz => ?_
  have hb' : Quiet (pan c n t).p (dbl (z • liftR B)) := hB.quiet z hz
  have hh := h.seen_rim hb' h₀.matchL (size_nn r m) h₀.pos hg' hβ hb ht ht' a
  rwa [see_pan,see_pan,pan_identity] at hh

end Seam
end Mol
end Plaquette
