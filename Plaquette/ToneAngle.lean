module

public import Plaquette.ToneRoot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Half angles, Poisson radius, and evaluation of the real kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


def ang (r : Coord n) : ℝ := π*r.val/side n

theorem C_eq (r : Coord n) : C r = cos (2 * ang r) := by
  have h := exp_nat (n:=n) r.val
  rw [ZMod.natCast_zmod_val] at h
  rw [C,h,Complex.exp_ofReal_mul_I_re,ang]
  congr 1
  ring

theorem S_eq (r : Coord n) : S r = sin (2 * ang r) := by
  have h := exp_nat (n:=n) r.val
  rw [ZMod.natCast_zmod_val] at h
  rw [S,h,Complex.exp_ofReal_mul_I_im,ang]
  congr 1
  ring

theorem C_mul (r : Coord n) (j : ℕ) : C (r*(j:Coord n)) = cos (2*j*ang r) := by
  have h := exp_nat (n:=n) r.val
  rw [ZMod.natCast_zmod_val] at h
  rw [C,← e_pow,h,← Complex.exp_nat_mul,← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold ang
  push_cast
  ring

theorem ang_low {r : Coord n} (hr : r ≠ 0) : 0 < ang r := by
  have hu : r.val ≠ 0 := by
    intro he
    apply hr
    rw [← ZMod.natCast_zmod_val r,he,Nat.cast_zero]
  unfold ang side
  positivity

theorem ang_high (r : Coord n) : ang r < π := by
  rw [ang,div_lt_iff₀ (Lpos n)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast r.val_lt) pi_pos

theorem sin_low {r : Coord n} (hr : r ≠ 0) : 0 < sin (ang r) :=
  sin_pos_of_pos_of_lt_pi (ang_low hr) (ang_high r)

theorem sin_rad {r : Coord n} (hr : r ≠ 0) :
    2 * (rad r:ℝ) ≤ side n * sin (ang r) := by
  have h := Lpos n
  have hp := pi_pos
  by_cases hc : ang r ≤ π/2
  · have ht := mul_le_sin (ang_low hr).le hc
    have ha : (rad r:ℝ) ≤ r.val := by exact_mod_cast min_le_left _ _
    refine le_trans (b := (side n:ℝ)*(2/π*ang r)) ?_ (mul_le_mul_of_nonneg_left ht h.le)
    rw [ang]
    field_simp
    linarith
  have ht := mul_le_sin (sub_nonneg.mpr (ang_high r).le)
    (show π - ang r ≤ π/2 by linarith)
  rw [sin_pi_sub] at ht
  have ha : (rad r:ℝ) ≤ (side n:ℝ) - r.val := by
    rw [← Nat.cast_sub r.val_lt.le]
    exact_mod_cast min_le_right _ _
  refine le_trans (b := (side n:ℝ)*(2/π*(π-ang r))) ?_ (mul_le_mul_of_nonneg_left ht h.le)
  rw [ang]
  field_simp
  linarith

def spin (z : ℝ) (w : ℝ) := ((w:ℂ) * Complex.exp ((z:ℂ)*Complex.I))
def coeff (z : ℝ) := cos z / (1+sin z)
def seed (z : ℝ) := spin (-z) (coeff z)

theorem spin_norm (z w : ℝ) : ‖spin z w‖ = |w| := by
  simp [spin,Complex.norm_exp_ofReal_mul_I]

theorem spin_re (z w : ℝ) : (spin z w).re = w*cos z := by
  simp [spin,Complex.exp_ofReal_mul_I_re]

theorem seed_norm {z : ℝ} (hz : 0 < sin z) :
    ‖seed z‖ * (1+sin z) ≤ 1 := by
  rw [seed,spin_norm,coeff,abs_div,abs_of_pos (by positivity : 0 < 1+sin z),
    div_mul_cancel₀ _ (by positivity)]
  exact abs_cos_le_one z

theorem seed_lt {z : ℝ} (hz : 0 < sin z) : ‖seed z‖ < 1 :=
  lt_of_mul_lt_mul_right (by linarith only [seed_norm hz,hz]) (by positivity : 0 ≤ 1+sin z)

theorem seed_char (p : Coord n) (z : ℝ) :
    seed z * e p = spin (2*ang p-z) (coeff z) := by
  have h := exp_nat (n:=n) p.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h,seed,spin,spin,mul_assoc,← Complex.exp_add]
  congr 2
  unfold ang
  push_cast
  ring

end Diagonal
end Height
end Plaquette
