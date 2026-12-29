module

public import Plaquette.BarHot
public import Plaquette.SillFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normal phase in the canonical ensemble up to an explicit positive value of βg². -/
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


theorem tile_count (n r m : ℕ) : Alcove.tiles n r m = 2 * size n r m := by
  have he := Alcove.all_modes n r m
  rw [card_mode] at he
  unfold size Crown.pop
  rw [nodes_eq]
  change _ = 2 * (_ * (Fintype.card (ZMod (m+1)) : ℝ))
  rw [ZMod.card]
  push_cast at he ⊢
  linarith only [he]

theorem Range.in_band (h : Range n r m k) : Alcove.Band n r m k := by
  rw [Alcove.Band,tile_count]
  push_cast
  constructor <;> linarith only [h.1,h.2,size_pos n r m]

theorem scaled_hot (h : Local.Matches l U d) (hl : |lam| ≤ 11/10) (hg : 0 ≤ g)
    (hβ : 0 < β) (hb : β*g^2 ≤ threshold r m q) (μ : ℝ) :
    Hot (model r m q U d g lam μ) β := by
  let G := model r m q U d g lam μ
  intro ρ h₁ h₂ j hj
  have hs := band h₁ h₂ hj
  have hm : ∀ᶠ n in atTop, valid (Modes n r m) (some (j n)) ∧ control G n (some (j n)) β := by
    filter_upwards [hs,Alcove.fixed h hl hg hβ.le hb μ] with n hn hf
    exact ⟨Bank.charge_ok hn.ok,hf _ hn.in_band (Bank.charge_ok hn.ok)⟩
  constructor
  · filter_upwards [hm] with n hn x y
    have he := exponential_of_control G hn.1 hn.2
    exact ⟨fun i l => he _ _ x y,average_bound G _ _ _ x y fun i j => he _ _ x y⟩
  intro i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (residual_zero β)
    (Eventually.of_forall fun n => abs_nonneg _)
    (hm.mono fun n hn => stiffness_of_control G hn.1 hβ hn.2 i)

end Tide

end Track
end Plaquette
