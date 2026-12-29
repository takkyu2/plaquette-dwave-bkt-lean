module

public import Plaquette.AbsorbMark
public import Plaquette.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform charge-one suppression for an arbitrary finite scaled temperature window. The decay factor τ is arbitrary in (0,1], with an explicit threshold for g. -/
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

def ceiling (r m q : ℕ) (b : ℝ) := 1024 + 16 * b * sizeCost r m q ^ 2 / Local.gap

def cost (r m q : ℕ) (b : ℝ) :=
  (5+2*(Fintype.card (Face r m):ℝ)) * ceiling r m q b

def radius (r m q : ℕ) (b τ : ℝ) := 8 * Real.exp (cost r m q b) / τ

def threshold (r m q : ℕ) (b τ : ℝ) :=
  min 1 (Local.gap / (64 * price (radius r m q b τ) * (1+sizeCost r m q)))

theorem ceiling_nn (r m q : ℕ) (hb : 0 ≤ b) : 0 ≤ ceiling r m q b := by
  unfold ceiling Local.gap
  positivity

theorem radius_gt (r m q : ℕ) (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    1 < radius r m q b τ := by
  have hp := ceiling_nn r m q hb
  have he : 1 ≤ Real.exp (cost r m q b) :=
    Real.one_le_exp_iff.mpr (by unfold cost; positivity)
  exact (lt_div_iff₀ ht).mpr (by linarith)

theorem threshold_pos (r m q : ℕ) (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    0 < threshold r m q b τ := by
  have hp := price_pos (radius_gt r m q hb ht ht')
  have hs := size_nonneg r m q
  unfold threshold Local.gap
  positivity

theorem common_cost (hl : Local.Matches l U d) (r m q : ℕ)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) :
    let x := contact r m q g lam (Local.mu l.X l.Y - Local.potential l U d g γ)
    payment β x ≤ ceiling r m q b ∧ debit β x ≤ ceiling r m q b := by
  intro x
  have he : β*x^2 ≤ b*sizeCost r m q^2 := energy_scale hl r m q hlam hγ hg hg' hβ hb
  have hh : Real.exp (-(β*Local.gap/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Local.gap; positivity))
  unfold payment debit ceiling Local.gap
  unfold Local.gap at hh
  constructor <;> linarith [mul_nonneg hβ (sq_nonneg x)]

theorem small (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    8 * price (radius r m q b τ) * outerBudget m q g lam ≤ Local.gap / 8 := by
  obtain ⟨hg₁,hg₂⟩ := le_min_iff.mp hg'
  have hp := price_pos (radius_gt r m q hb ht ht')
  have hs := size_nonneg r m q
  have he := (contact_le _ _ _ _ _ _).trans (scale_bound hl r m q hlam hγ hg hg₁)
  have hd := (le_div_iff₀ (by positivity)).mp hg₂
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8 * price (radius r m q b τ))).trans ?_
  linarith [mul_nonneg hg hp.le]

theorem cost_count (hb : 0 ≤ b) {x y : ℝ}
    (hx : x ≤ ceiling r m q b) (hy : y ≤ ceiling r m q b)
    {s A : Finset (Bond n)} (hs : s.card ≤ 5 * side n) (ha : A.card = side n) :
    (vertices A).card * (Fintype.card (Face r m) * y) + s.card*x ≤ side n * cost r m q b := by
  have hv : (vertices A).card ≤ 2 * A.card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  rw [ha] at hv
  have hv' : ((vertices A).card : ℝ) ≤ 2 * side n := by exact_mod_cast hv
  have hs' : (s.card : ℝ) ≤ 5 * side n := by exact_mod_cast hs
  have hc := ceiling_nn r m q hb
  unfold cost
  calc
    _ ≤ 2 * (side n : ℝ) * (Fintype.card (Face r m) * ceiling r m q b) +
        5 * side n * ceiling r m q b := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity))
          (by positivity)).trans (mul_le_mul_of_nonneg_right hv' (by positivity))
      · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
          (mul_le_mul_of_nonneg_right hs' hc)
    _ = _ := by ring
end Odd
end Plaquette
