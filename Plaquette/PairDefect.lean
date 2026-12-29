module

public import Plaquette.StablePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The bound also controls the unnormalised two-source trace for real background angles in both directions. -/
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

variable {τ b γ : ℝ}

open Flux Harmonic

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
    (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) (a : Bool) (t : AnglesR) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    ‖run c n β t (rim n a) B - run c n β t ∅ B‖ ≤ 4 * τ^side n * baseZ c n none β t := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have h : Physical (pan c n t) q U d g lam (Local.potential l U d g γ) :=
    pan_physical n t r m q U d g lam _
  refine parts _ _ _ fun z hz => ?_
  have hb' : Quiet (pan c n t).p (dbl (z • liftR B)) := hB.quiet z hz
  have hh := h.seen_rim hb' hl hlam hγ hg hg' hβ hb ht ht' a
  rwa [see_pan,see_pan,pan_identity] at hh

end Odd
end Plaquette
