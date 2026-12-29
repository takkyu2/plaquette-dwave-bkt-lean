module

public import Plaquette.BarStiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Recover the canonical d-wave insertion after summing both winding components. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
  (hn : Large (expense P r m q) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m q k)
  {G : Cell (Orb r m) (Inside r m q) (Channel m q)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m q) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m q) (2*bound c) n ≤ t₁)
  (hK : (c:ℝ) ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m q) P.β (scaleD P) K t₁ n)

def AtPair (c : ℕ) (K α : ℝ) (x y : Site n) (s : ℝ) :=
  (51/100*α ≤ gain K x y*s ∧ gain K x y*s ≤ 112/100*α) ∧
  1/300*(1+(R (x-y):ℝ))^(-faster c) ≤ s ∧ s ≤ 1/3*(1+(R (x-y):ℝ))^(-slow c)

include h hK hM in
theorem at_pair {s : ℝ} (hs : 51/100*scaleD P ≤ gain K x y*s ∧
    gain K x y*s ≤ 112/100*scaleD P) : AtPair c K (scaleD P) x y s := by
  obtain ⟨hl,hu⟩ := scaled h.cell_count hK hM x y
  have hp := gain_pos K x y
  refine ⟨hs,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1/300)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith [hs.1,h.weight]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← div_eq_mul_inv,le_div_iff₀ hp];linarith [hs.2,h.max_weight]

theorem mean_lower {G : Cell (Orb r m) (Inside r m q) (Channel m q)} {D : ℝ}
    (hl : ∀ i j, D ≤ corr G (some k) β (corner r i) (corner r j) x y) :
    D ≤ avgCorr G (corner r) (some k) β x y := by
  rw [avgCorr_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => sum_le_sum fun j _ => hl i j)) (sq_nonneg _))
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const,card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp

include h hk hb ha h₂ he hK hM hc
theorem pair (hn : 53760000 ≤ n) (hne : x ≠ y) (i j : Copy m)
    (hxy : Sample (observable (corner r i) (corner r j) x y)) :
    AtPair c K (scaleD P) x y (corr G (some k) P.β (corner r i) (corner r j) x y) := by
  have hh := (h.whole hn hc hK hM hne i j).1
  have hL := h.weight
  have hu : |gain K x y * corr (hub P r m q) none P.β (corner r i) (corner r j) x y| ≤
      2*bound c := by
    rw [abs_le]
    constructor <;> linarith [h.great,h.max_weight]
  have hd := abs_le.mp ((correlation h hk hb ha i j hxy (h.great.trans hK) hu).trans he)
  apply at_pair h hK hM
  constructor <;> linarith

theorem pairs (hn : 53760000 ≤ n) (hne : x ≠ y)
    (hxy : ∀ i j : Copy m, Sample (observable (corner r i) (corner r j) x y)) :
    (∀ i j, AtPair c K (scaleD P) x y (corr G (some k) P.β (corner r i) (corner r j) x y)) ∧
      AtPair c K (scaleD P) x y (avgCorr G (corner r) (some k) P.β x y) := by
  have hs := fun i j => pair h hk hb ha h₂ he hK hM hc hn hne i j (hxy i j)
  have hp := gain_pos K x y
  refine ⟨hs,at_pair h hK hM ?_⟩
  rw [← div_le_iff₀' hp,← le_div_iff₀' hp]
  refine ⟨mean_lower (fun i j => (div_le_iff₀' hp).mpr (hs i j).1.1),?_⟩
  refine (le_abs_self _).trans (average_bound _ _ _ _ _ _ ?_)
  intro i j
  have hb₁ := (hs i j).2.1
  rw [abs_of_nonneg ((by positivity : 0 ≤ 1/300 * (1+(R (x-y):ℝ))^(-faster c)).trans hb₁)]
  exact (le_div_iff₀' hp).mpr (hs i j).1.2

end Tide

end Track
end Plaquette
