module

public import Plaquette.Molecule
public import Plaquette.Spin
import Mathlib.Tactic.Positivity

/-! The two microscopic applications, including node averages. -/

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology

namespace Plaquette

section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    {m n : ℕ} (c : Cell P I E) (v : Copy m → Fin 4 → P)

def avgPair (x : Site n) : Op (Mode n P) :=
  (Fintype.card (Copy m) : ℝ)⁻¹ • ∑ a : Copy m, pair (v a) x

def avgCorr (k : Option ℕ) (β : ℝ) (x y : Site n) : ℝ :=
  thermal k (H c n) β (avgPair v x * (avgPair v y)ᵀ)

theorem avgCorr_eq (k : Option ℕ) (β : ℝ) (x y : Site n) :
    avgCorr c v k β x y = (Fintype.card (Copy m) : ℝ)⁻¹ ^ 2 *
      ∑ a, ∑ b, corr c k β (v a) (v b) x y := by
  have bs {α : Type} [Fintype α] (f : α → Op (Mode n P)) :
      block k (∑ a, f a) = ∑ a, block k (f a) := by
    ext
    simp [block, Matrix.sum_apply]
  have bm (t : ℝ) (A : Op (Mode n P)) : block k (t • A) = t • block k A := rfl
  simp only [avgCorr, avgPair, transpose_smul, transpose_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum, corr, thermal, observable, bm, bs, trace_smul, trace_sum,
    smul_eq_mul, ← Finset.sum_div, sq, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, mul_div_assoc]

theorem avg_power {k : Option ℕ} (hk : valid (Mode n P) k) {β : ℝ} (hβ : 0 ≤ β)
    (x y : Site n) : |avgCorr c v k β x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-eta c β) := by
  rw [avgCorr_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun b _ => power_bound c hk hβ (v a) (v b) x y))))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

end

set_option synthInstance.maxSize 1024

theorem square_upper (r m q : ℕ) (U d g lam μ β : ℝ) (hβ : 0 < β) :
    let c := Square.model r m q U d g lam μ
    0 < eta c β ∧
    (∀ (n : ℕ) (k : Option ℕ), valid (Mode n (Square.Orb r m)) k →
      0 < Z k (H c n) β ∧ ∀ x y : Site n,
        (∀ a b : Copy m, |corr c k β (Square.corner r a) (Square.corner r b) x y| ≤
          (1 + (R (y-x) : ℝ)) ^ (-eta c β)) ∧
        |avgCorr c (Square.corner r) k β x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-eta c β)) ∧
    ∀ (k : ℕ → Option ℕ), (∀ n, valid (Mode n (Square.Orb r m)) (k n)) →
      ∀ (a b : ℕ → Copy m) (x : ∀ n, Site n),
        Tendsto (fun n => meanAbs c n (k n) β (Square.corner r (a n))
          (Square.corner r (b n)) (x n)) atTop (𝓝 0) := by
  intro c
  refine ⟨eta_pos c hβ.le, fun n k hk => ⟨Z_pos c hk β, fun x y => ⟨fun a b =>
    power_bound c hk hβ.le _ _ _ _, avg_power c _ hk hβ.le _ _⟩⟩, ?_⟩
  exact fun k hk a b x => no_condensation c hβ.le k hk _ _ x

theorem molecular_upper (r m : ℕ) (U d μ t α g C ν β : ℝ) (hβ : 0 < β) :
    let c := Molecule.model r m U d μ t α g C ν
    0 < eta c β ∧
    (∀ (n : ℕ) (k : Option ℕ), valid (Mode n (Molecule.Orb r m)) k →
      0 < Z k (H c n) β ∧ ∀ x y : Site n,
        (∀ a b : Copy m, |corr c k β (Molecule.corner r a) (Molecule.corner r b) x y| ≤
          (1 + (R (y-x) : ℝ)) ^ (-eta c β)) ∧
        |avgCorr c (Molecule.corner r) k β x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-eta c β)) ∧
    ∀ (k : ℕ → Option ℕ), (∀ n, valid (Mode n (Molecule.Orb r m)) (k n)) →
      ∀ (a b : ℕ → Copy m) (x : ∀ n, Site n),
        Tendsto (fun n => meanAbs c n (k n) β (Molecule.corner r (a n))
          (Molecule.corner r (b n)) (x n)) atTop (𝓝 0) := by
  intro c
  refine ⟨eta_pos c hβ.le, fun n k hk => ⟨Z_pos c hk β, fun x y => ⟨fun a b =>
    power_bound c hk hβ.le _ _ _ _, avg_power c _ hk hβ.le _ _⟩⟩, ?_⟩
  exact fun k hk a b x => no_condensation c hβ.le k hk _ _ x

end Plaquette
