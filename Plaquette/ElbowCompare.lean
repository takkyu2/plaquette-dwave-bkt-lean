module

public import Plaquette.ElbowMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform finite-size error after restoring the normalization of the physical coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable {w : Winding} {C : Winding → ℝ} {M : Mark n → Winding → ℝ} {α ε z : ℝ}

def gap (M : Mark n → Winding → ℝ) (C : Winding → ℝ) (v : ℝ) (w : Winding) :=
  average M w - v*C w

theorem triangular {x y t u r : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ u) (hz : |r| ≤ ε) :
    |x+y+r| ≤ t+u+ε :=
  (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hx hy)) hz)

theorem Readout.error (h : Readout l F C M α z ε)
    (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) (hs : ∀ X, Summable (F X univ))
    (ht : Track.Rain.Stage n a) (hw : Horizon.near n w) :
    |gap M C (α*signal a l F) w| ≤
      16*ε+(1+ε)*noise a (radius b l) n+|α*signal a l F| * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.closed 0)
  have hz : 0 < noise a (radius b l) n :=
    div_pos (div_pos (by norm_num)
      (Coarse.Sky.window_pos ha (radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) l) n)) (volume n)
  by_cases hp : IsPair w
  · obtain ⟨w,rfl⟩ := hp
    have h₁ := mean_close (h.marked w)
    have h₂ := mul_le_mul_of_nonneg_left (h.closed w) (abs_nonneg (α*signal a l F))
    have hx := compare hf ha hb hs l ht hw
    have h₃ := mul_le_mul (mul_le_of_le_one_left (abs_nonneg (z*loop (F ∅) 0)) h.weight |>.trans h.scale)
      hx (abs_nonneg _) (by positivity)
    rw [← abs_mul,← abs_mul] at h₃
    rw [← abs_mul,← abs_neg] at h₂
    refine le_trans ?_ (triangular h₁ h₃ h₂)
    have hu : loop (F ∅) 0 ≠ 0 := by
      rw [at_zero ha (hf.cost ha hb)]
      exact ((hf.cost ha hb).bulk_pos ha).ne'
    unfold gap response
    apply le_of_eq
    apply congrArg abs
    field_simp
    ring
  obtain ⟨hc,hm⟩ := h.odd w hp
  refine (abs_sub ..).trans (add_le_add ((mean_bound hm).trans
    (le_add_of_nonneg_right (by positivity))) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

end Elbow
end Plaquette
