module

public import Plaquette.Channel
import Mathlib.Tactic.Linarith

/-! Two marked crossings in an otherwise isolated half-box. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Set
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {B D E : Field ι} {A X Y : Sq ι} {x t s p q : ℝ}

theorem twice_zero (hB : Waves ι B) (hD : Waves ι D) (hE : Waves ι E)
    (hd : Contains B D) (he : Contains B E)
    (ht : 0 < t) (hz : defect (run A B t) x = 0) (hs : s ∈ Icc 0 t) :
    defect (run A 0 s * D * run A 0 (t-s) * E) x = 0 := by
  have hu := fixed_first A x hB (Kernel.base Waves.one) hE he ht
    (by rw [mul_one]; exact hz) (right_mem_Icc.mpr ht.le)
  rw [mark,sub_self,time_zero,mul_one,mul_one] at hu
  have hv := fixed_first A x hB (Kernel.base hE) hD hd ht hu hs
  let F := D * run A 0 (t-s) * E
  have hf : Kernel F := ((Kernel.base hD).mul
    (kernel_exp A Waves.zero (sub_nonneg.mpr hs.2))).mul (Kernel.base hE)
  have hx : defect (run A B s * F) x = 0 := by
    rw [mark] at hv
    simpa only [F,mul_assoc] using hv
  have hw := vanishing A x hB hf hx (left_mem_Icc.mpr hs.1)
  simp only [stage,time_zero,one_mul,sub_zero,F,mul_assoc] at hw
  simpa only [mul_assoc] using hw

def signal (A X Y : Sq ι) (t s : ℝ) :=
  (exp (s • A) * X * exp ((t-s) • A) * Y).trace

theorem dark (hB : Waves ι B)
    (hd : Contains B (wave X p)) (he : Contains B (wave Y q))
    (ht : 0 < t) (hz : defect (run A B t) x = 0)
    (hne : Real.cos ((p+q)*x) ≠ 1) (hs : s ∈ Icc 0 t) :
    signal A X Y t s = 0 := by
  have hw := twice_zero hB (.base _ _) (.base _ _) hd he ht hz hs
  rw [idle,idle,Waves.product,Waves.product,Waves.product,zero_add,add_zero,
    defect_wave,mul_eq_zero] at hw
  exact sq_eq_zero_iff.mp (hw.resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

end Mirror
end Plaquette
