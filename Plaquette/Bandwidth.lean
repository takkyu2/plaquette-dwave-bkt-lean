module

public import Plaquette.Exchange
public import Plaquette.StrongPower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The grand-canonical chemical-potential window and volume-independent constants
uniform across all parameters in the stated rectangles. -/
@[expose] public section
noncomputable section
namespace Plaquette
namespace Local
open Tensor

def detune (l : Levels) (U d γ : ℝ) :=
  (bias l U d + γ * (J l U d + anis l U d))/2

def potential (l : Levels) (U d g γ : ℝ) := mu l.X l.Y + detune l U d γ * g^2

variable {l : Levels} {U d γ : ℝ}

theorem Matches.J_upper (h : Matches l U d) : J l U d < 364 := by
  have hu : (gap+gap) * B24 l U d ≤ br (srcSB l) (srcSB l) :=
    h.aboveSB.bound (by norm_num [gap])
  have hp : 0 ≤ pitchS l := by linarith [h.pitch.1]
  have hq : 0 ≤ pitchB l := by linarith [h.pitch.2.2.1]
  have hs := sLen_pos l
  have hb := bLen_pos l
  have hm : 0 ≤ 4*pitchS l*pitchB l/(sLen l*bLen l) := by positivity
  rw [sb_norm,gap] at hu
  rw [J]
  linarith [h.boundMinus.1,(split_resol l U d).1,(split_resol l U d).2]

theorem Matches.detune_bound (h : Matches l U d) (hg : |γ| ≤ 201/500) :
    |detune l U d γ| ≤ 148 := by
  have hb : |bias l U d| ≤ 3 := by
    rw [bias,abs_le]
    constructor <;> linarith [h.bound22.1,h.bound22.2,h.bound44.1,h.bound44.2]
  obtain ⟨he,ha,hz⟩ := h.exchange
  have hp : |J l U d + anis l U d| ≤ 728 := by
    rw [abs_le]; constructor <;> linarith [h.J_upper]
  have ht : |γ * (J l U d + anis l U d)| ≤ (201/500)*728 := by
    rw [abs_mul]
    exact mul_le_mul hg hp (abs_nonneg _) (by norm_num)
  have hh := (abs_add_le (bias l U d) (γ * (J l U d + anis l U d))).trans (add_le_add hb ht)
  rw [detune,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem Matches.window (h : Matches l U d) (γ : ℝ) :
    (2 * detune l U d γ - bias l U d) / (J l U d + anis l U d) = γ := by
  have hn : 0 < J l U d + anis l U d := by linarith [h.exchange.1,h.exchange.2.1]
  rw [div_eq_iff hn.ne',detune]
  ring

end Local

namespace Square
def sizeCost (r m q : ℕ) := contact r m q 1 (11/10) 148

theorem size_nonneg (r m q : ℕ) : 0 ≤ sizeCost r m q := contact_nonneg _ _ _ _ _ _

theorem scale_identity (r m q : ℕ) (g lam a : ℝ) :
    contact r m q g lam (a*g) = |g| * contact r m q 1 lam a := by
  unfold contact innerBudget outerBudget halfBudget weak
  simp only [abs_mul,one_mul]
  ring

theorem contact_mono (r m q : ℕ) {u v a b : ℝ} (hu : |u| ≤ |v|) (ha : |a| ≤ |b|) :
    contact r m q 1 u a ≤ contact r m q 1 v b := by
  unfold contact innerBudget outerBudget halfBudget
  simp only [abs_mul]
  gcongr

variable {U d g lam γ : ℝ} {l : Local.Levels}

theorem scale_bound (h : Local.Matches l U d) (r m q : ℕ)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    contact r m q g lam (Local.mu l.X l.Y - Local.potential l U d g γ) ≤
       g * sizeCost r m q := by
  have he : Local.mu l.X l.Y - Local.potential l U d g γ =
      (-(Local.detune l U d γ) * g)*g := by rw [Local.potential]; ring
  rw [he,scale_identity,abs_of_nonneg hg]
  refine mul_le_mul_of_nonneg_left (contact_mono _ _ _ ?_ ?_) hg
  · rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/10)]
  · rw [abs_mul,abs_neg,abs_of_nonneg hg,abs_of_pos (by norm_num : (0:ℝ) < 148)]
    exact (mul_le_mul_of_nonneg_right (h.detune_bound hγ) hg).trans
      (mul_le_of_le_one_right (by norm_num) hg')

end Square
end Plaquette
