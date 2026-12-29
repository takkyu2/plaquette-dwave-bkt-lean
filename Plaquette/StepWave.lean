module

public import Plaquette.StablePair
public import Plaquette.OddFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fourier tests at both seams turn a sign into a single multiplier on each integer winding vector. -/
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

def half (a : Bool) := spike a ((↑(2*Real.pi)):ℂ)
def stepMark (a : Bool) : LinkField n := ((↑(2*Real.pi):ℂ) • seam a)

theorem half_sign (j : Winding) (a : Bool) (h : ¬ Even (j a)) :
    Complex.exp (phase j (half a)) = -1 := by
  rw [half,phase_spike]
  exact odd_character _ h

theorem half_trace (a : Bool) (x : Angles) :
    traceField (angles (half a + x)) = (stepMark a + traceField (angles x) : LinkField n) := by
  rw [stepMark,← angle_spike,half]
  funext e
  simp [traceField,angles,add_mul,mul_add]

theorem halve {F : Angles → ℂ} {A : Winding → ℂ} (hf : Laurent F A)
    {M : ℝ} (a : Bool)
    (h : ∀ x, ‖F (half a + irot x) - F (irot x)‖ ≤ M)
    (j : Winding) (hj : ¬Even (j a)) : 2 * ‖A j‖ ≤ M := by
  have hs : Laurent (fun z => F (half a + z) - F z)
      (fun m => (Complex.exp (phase m (half a)) - 1) * A m) := by
    intro z
    refine ((hf _).sub (hf z)).congr_fun fun m => ?_
    rw [phase_plus,Complex.exp_add]
    ring
  have hb := hs.estimate 0 j (M:=M) (fun x => by rw [zero_add]; exact h x)
  simpa only [phase_zero,Complex.zero_re,Real.exp_zero,one_mul,half_sign j a hj,
    show (-1:ℂ)-1 = -2 by norm_num,norm_mul,norm_neg,Complex.norm_ofNat] using hb

theorem gen_mark {κ : Type} (A : Sq κ) (T : Bond n → Sq κ) (a : Bool) (v : LinkField n) :
    gen A T 1 (stepMark a + v) = gen A T (signField (rim n a)) v := by
  simp only [gen,Pi.one_apply,one_mul,Pi.add_apply,neg_add,Complex.exp_add,stepMark,
    insert_sign,both_signs]

end Odd
end Plaquette
