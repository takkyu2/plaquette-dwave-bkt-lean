module

public import Plaquette.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bounds on disks of arbitrary neutral directions from compactly supported probes. The coefficients are measured separately in the two real directions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}

variable {T : Tagged n → ℂ} {x y : Face n} {d : ℝ}

theorem fee_limit {I : Flow n} (hi : Measured j I p) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hp : p ≤ 1/128) (hq : q ≤ 1/128) : chargeFee h j I p q ≤ Real.exp 1 := by
  have he := mul_le_mul_of_nonneg_left (add_le_add hp hq) hh
  have hb := pow_le_pow_left₀ hi.1 hp 2
  refine (mul_le_mul_of_nonneg_right hi.pay (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he,hb,hu]

theorem Guard.tiny (H : Guard s h j X T M) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (ha : a+15*spanR j ≤ margin j)
    (hx : AtScale X a (lengthR j) 1 x p) (hy : AtScale X a (lengthR j) 1 y q)
    (hp : p ≤ 1/128) (hq : q ≤ 1/128) : ‖T (0,pack x y)‖ ≤ M * Real.exp 1 := by
  obtain ⟨I,hI,hv,hi⟩ := hx.test hr
  have hs := span_pos j
  have hb : Paid s j X (0,pack x y) 0 I y p q :=
    ⟨by rw [hI]; rfl,by rw [hy.zero_sum,Int.cast_zero,mul_zero],
      fun i => (hv i).mono (by omega) (Finset.Subset.refl _),
      by rw [hI]; exact hx.mono (Finset.Subset.refl _) (by omega) le_rfl,
      hy.mono (Finset.Subset.refl _) (by omega) (by decide)⟩
  exact (H.le hb).trans (mul_le_mul_of_nonneg_left (fee_limit hi hh hu hp hq) H.nonneg)

theorem tiny_coefficient {z : ℂ} (hd : 0 < d) (hz : ‖z‖ ≤ d⁻¹)
    (hp : 0 ≤ p) (hu : 256*p ≤ d) :
    |z.re| * p + |z.im| * p ≤ 1/128 := by
  rw [← add_mul]
  have he := add_le_add ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_im_le_norm z).trans hz)
  refine (mul_le_mul_of_nonneg_right he hp).trans ?_
  field_simp; linarith

theorem Guard.disk (H : Guard s h j X T M) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (ha : a+15*spanR j ≤ margin j)
    (hx : AtScale X a (lengthR j) 1 x p) (hy : AtScale X a (lengthR j) 1 y p)
    (hd : 0 < d) (hp : 256*p ≤ d) :
    InDisk (ray (fun u => T (0,u)) (pack x y)) d⁻¹ (M * Real.exp 1) := by
  refine ⟨H.origin.on_ray _,fun t ht => ?_⟩
  have he := tiny_coefficient hd ht (hx.nonneg (lengthR_pos _)) hp
  rw [ray,← pack_complex]
  exact H.tiny hh hu hr ha ((hx.mul _).sub (hy.mul _)) ((hx.mul _).add (hy.mul _))
    he (by rw [add_comm]; exact he)

end Test
end Plaquette
