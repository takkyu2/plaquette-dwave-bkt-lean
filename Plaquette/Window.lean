module

public import Plaquette.Bandwidth
public import Plaquette.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformity on the full grand-canonical window of the subdivided four-site array.
The fixed inverse-temperature bound here is on β g². -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette

theorem average_bound {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    {m n : ℕ} (c : Cell P I E) (v : Copy m → Fin 4 → P) (k : Option ℕ)
    (β : ℝ) (x y : Site n) {a : ℝ}
    (h : ∀ i j, |corr c k β (v i) (v j) x y| ≤ a) :
    |avgCorr c v k β x y| ≤ a := by
  rw [avgCorr_eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun j _ => h i j))))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const,card_univ,nsmul_eq_mul]
  field_simp

namespace Square
set_option synthInstance.maxSize 4096

def fixedCost (r m q : ℕ) (b : ℝ) :=
  (8 * b * sizeCost r m q ^ 2 / Local.gap + 1024) / 65536

theorem fixed_nonneg (r m q : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ fixedCost r m q b := by
  unfold fixedCost Local.gap
  positivity

variable {l : Local.Levels} {U d g lam μ β b γ : ℝ}

theorem energy_scale (h : Local.Matches l U d) (r m q : ℕ)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hβ : 0 ≤ β) (hb : β * g^2 ≤ b) :
    β * contact r m q g lam (Local.mu l.X l.Y - Local.potential l U d g γ)^2 ≤
      b * sizeCost r m q ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (contact_nonneg _ _ _ _ _ _)
    (scale_bound h r m q hlam hγ hg hg') 2) hβ).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem window_cost (h : Local.Matches l U d) (r m q : ℕ)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hβ : 0 ≤ β) (hb : β * g^2 ≤ b) :
    pCost r m q g lam (Local.mu l.X l.Y - Local.potential l U d g γ) β ≤ fixedCost r m q b := by
  have he := energy_scale h r m q hlam hγ hg hg' hβ hb
  have hh : Real.exp (-(β*Local.gap/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Local.gap; positivity))
  unfold pCost payment fixedCost Local.gap
  unfold Local.gap at hh
  linarith

theorem leakage_window (h : Local.Matches l U d) (r m q : ℕ)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hβ : 0 ≤ β) (hb : 1 ≤ β*g^2) (hb' : β * g^2 ≤ 2) (n : ℕ)
    (x : Site n) (z : Face r m) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    let Q := Wedge.embed (place x z) (Local.high l)
    0 ≤ thermal none (H c n) β Q ∧
    thermal none (H c n) β Q ≤
      ((32 * sizeCost r m q ^ 2 / Local.gap + 1024)/Local.gap) * g^2 := by
  intro c Q
  let : Nonempty (Sector (Modes n r m) none) := ⟨∅, Or.inl rfl⟩
  have hp : 0 ≤ thermal none (H c n) β Q :=
    Gibbs.positive ((block_symm none (H_symm c n)).smul (-β))
      ((Amplify.grand (Modes n r m)).proj (Wedge.projection (place x z)
        (Local.high_proj l))).nonneg
  refine ⟨hp,?_⟩
  have he := energy_scale h r m q hlam hγ hg hg' hβ hb'
  have hh : Real.exp (-(β*Local.gap/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Local.gap; positivity))
  have hu : β*Local.gap*thermal none (H c n) β Q ≤
      32 * sizeCost r m q ^ 2 / Local.gap + 1024 := by
    refine (escape_full h hβ n r m q g lam _ x z).trans ?_
    unfold Local.gap at hh ⊢
    linarith
  have hm := mul_le_mul_of_nonneg_right hu (sq_nonneg g)
  have hv := mul_le_mul_of_nonneg_right hb hp
  unfold Local.gap at hm ⊢
  linarith

/-- Positive exponent uniform in g at every bounded βg². In particular b=2
covers the low-temperature interval without coupling g to n. -/
theorem square_window (r m q : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3)
    (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    let η := exponent (fixedCost r m q b)
    0 < η ∧ ∃ l : Local.Levels, Local.Matches l U d ∧
      ∀ (g lam γ β : ℝ), 0 ≤ g → g ≤ 1 → |lam| ≤ 11/10 → |γ| ≤ 201/500 →
      0 ≤ β → β*g^2 ≤ b →
      let c := model r m q U d g lam (Local.potential l U d g γ)
      ∀ (n : ℕ) (x y : Site n),
      (∀ i j, |corr c none β (corner r i) (corner r j) x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-η)) ∧
      |avgCorr c (corner r) none β x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-η) := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  intro η
  refine ⟨exp_pos (fixed_nonneg _ _ _ hb),l,h,?_⟩
  intro g lam γ β hg hg' hlam hγ hβ hB c n x y
  have he := strong_upper (n := n) h hβ r m q g lam (Local.potential l U d g γ)
    (window_cost h r m q hlam hγ hg hg' hβ hB)
  exact ⟨fun i j => he _ _ x y,average_bound c _ _ _ x y fun i j => he _ _ x y⟩

end Square
end Plaquette
