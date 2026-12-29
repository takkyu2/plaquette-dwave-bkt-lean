module

public import Plaquette.SlatePole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Diagonal calibration and a uniform boundary estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


open SpinWave Diagonal

theorem ell_diag (hx : 0 < x) : ell x x = log x + log 2 / 2 := by
  rw [ell,d,← two_mul,log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  ring

theorem transverse (hx : 0 < x) (hy : |y| ≤ x) : |ell x x - ell x y| ≤ 1 := by
  have hp : 0 < d x y := by unfold d; positivity
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have he := log_le_log hp (show d x y ≤ d x x by unfold d; linarith)
  have hf := log_le_log (show 0 < x^2 by positivity)
    (show x^2 ≤ d x y by unfold d; nlinarith [sq_nonneg y])
  rw [log_pow] at hf
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hl : 0 ≤ ell x x - ell x y := by unfold ell; linarith
  rw [abs_of_nonneg hl,ell_diag hx,ell]
  norm_num at hf
  linarith

theorem along {a : ℤ} (ha : 16 ≤ a) (hm : 2*a ≤ side n) :
    |offset n a a| ≤ 4/(a:ℝ) + 36*(a:ℝ)/side n := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hi : ((a.natAbs:ℕ):ℝ) = a := by
    rw [← Int.cast_natCast,show (a.natAbs:ℤ) = a by omega]
  have hz : rad (a:Coord n) = a.natAbs := rad_int a (by omega)
  have hr : atPoint n a a = diag n a.natAbs := by
    rw [atPoint,← diag_pair,hz]
  have hd := diag_err (n:=n) (r:=a.natAbs) (by omega)
  have hs := log_series (k:=a.natAbs) (by omega)
  rw [hi] at hd hs
  rw [offset,ell_diag hp,constant,hr]
  have h :
      |π * diag n a.natAbs - series a.natAbs| ≤ 36*(a:ℝ)/side n := by
    rw [show π * diag n a.natAbs - series a.natAbs =
      π*(diag n a.natAbs - series a.natAbs/π) by rw [mul_sub,mul_div_cancel₀ _ pi_pos.ne'],
      abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul pi_lt_four.le hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [abs_le] at h hs ⊢
  constructor <;> linarith only [h.1,h.2,hs.1,hs.2]

theorem rough {a b : ℤ} (ha : 16 ≤ a) (hm : 2*a ≤ side n) (hb : |b| ≤ a) :
    |offset n a b| ≤ 40 := by
  have hp : 16 ≤ (a:ℝ) := by exact_mod_cast ha
  have hl : 2*(a:ℝ) ≤ side n := by exact_mod_cast hm
  have hc : 0 < (a:ℝ) := by linarith
  have he := transverse hc (y:=b) (by exact_mod_cast hb)
  have hd := (along ha hm).trans (show 4/(a:ℝ) + 36*(a:ℝ)/side n ≤ 20 from
    (add_le_add (show 4/(a:ℝ) ≤ 2 by rw [div_le_iff₀ hc];linarith)
      (show 36*(a:ℝ)/side n ≤ 18 by rw [div_le_iff₀ (Lpos n)];linarith)).trans_eq (by norm_num))
  have hb' := abs_le.mp hb
  have hr := axial (a:Coord n) (b:Coord n)
    (by rw [rad_int _ (by omega),rad_int _ (by omega)];omega)
  rw [diag_pair] at hr
  have hs : |π*(atPoint n a b-atPoint n a a)| ≤ 4*4 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_le_mul pi_lt_four.le hr (abs_nonneg _) (by norm_num)
  unfold offset at hd ⊢
  rw [abs_le] at hd hs he ⊢
  constructor <;> linarith only [hd.1,hd.2,hs.1,hs.2,he.1,he.2]

end Slate
end Height
end Plaquette
