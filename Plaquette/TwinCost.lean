module

public import Plaquette.TwinCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform control of an actual pair insertion at two simultaneous complex boundary twists, in any number sector. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

theorem with_pair {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {B : Matrix J J ℝ}
    (hB : Bound B 1) (A : CM J) :
    ‖(exp A * liftR B).trace‖ ≤ (exp (symmPart (dbl A))).trace := by
  let Z := (exp A * liftR B).trace
  have aux (z : ℂ) (hz : |z.re| + |z.im| = 1) :
      2*|(z * Z).re| ≤ (exp (symmPart (dbl A))).trace := by
    have hb := hB.dbl z
    rw [hz, one_mul] at hb
    have h := abs_insertion hb zero_le_one (dbl A)
    rw [← dbl_exp,← dbl_mul,Matrix.mul_smul,dbl_trace,trace_smul,smul_eq_mul,one_mul,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact h
  have hr := aux 1 (by simp)
  have hi := aux Complex.I (by simp)
  simp [Complex.mul_re] at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im Z).trans (by linarith)

theorem extra_small (p : AnglesR) (z : Angles) (hp : ∀ i, |p i| ≤ 2) (hz : ∀ i, |(z i).im| ≤ 4) :
    (-extra p z).re ≤ 8 := by
  have h (i : Bool) : |(z i).im * p i| ≤ 8 := by
    rw [abs_mul]
    exact (mul_le_mul (hz i) (hp i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  simp [extra,Complex.mul_re]
  linarith [(abs_le.mp (h false)).1,(abs_le.mp (h true)).1]

def grant (p : ℝ) := 2 * Real.exp (8 + (8 + 32*Real.pi)*p)
theorem grant_pos (p : ℝ) : 0 < grant p := by unfold grant; positivity

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem trace_bound (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    {B : RealOp P n k} (hB : Bound B 1) {p : AnglesR}
    (hp : placed c k β B p) (hp' : ∀ i, |p i| ≤ 2)
    (z : Angles) (hz : ∀ i, |(z i).im| ≤ 4) :
    ‖twin c k β B (traceField z)‖ ≤ grant (bare c β) * Z k (H c n) β := by
  let := sector_nonempty hk
  have he : twin c k β B (traceField z) =
      Complex.exp (-extra p z)*twin c k β B (sweep z) := by
    rw [lift_angles c k β hk B p hp,← mul_assoc,← Complex.exp_add,neg_add_cancel,
      Complex.exp_zero,one_mul]
  have hd := with_pair hB (gen (localGen c k β n) (edgeGen c k β) 1 (sweep z))
  rw [locker_eq] at hd
  have ht := hd.trans ((locker_cover c n k β hk hβ _ _ hz).trans (mul_le_mul_of_nonneg_left
    (real_cover c n k β hk hβ _) (Real.exp_pos _).le))
  rw [he,norm_mul,Complex.norm_exp]
  refine (mul_le_mul (Real.exp_le_exp.mpr (extra_small p z hp' hz))
    ht (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [grant,add_mul 8 (32*Real.pi),Real.exp_add,Real.exp_add]
  ring

end Harmonic
end Plaquette
