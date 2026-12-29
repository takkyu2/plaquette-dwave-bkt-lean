module

public import Plaquette.BarPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical estimates uniform in the integer electron number, with the physical onsite term retained. -/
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

def neutral (P : Tuning) (r m q : ℕ) :=
  model r m q P.U P.d P.g P.lam 0

/-- Prove the offset for a free scalar before instantiating the spectral formula.
This also keeps the chemical potential out of conversion between projections. -/
theorem model_offset (r m q : ℕ) (U d g lam μ : ℝ) :
    Bank.Offset (model r m q U d g lam 0) (model r m q U d g lam μ) μ :=
  ⟨rfl,rfl,rfl,fun _ => by simp [model]⟩

theorem unshift (P : Tuning) (r m q : ℕ) :
    Bank.Offset (neutral P r m q) (hub P r m q) (chemical P) :=
  model_offset r m q P.U P.d P.g P.lam (chemical P)

def Gauge (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (l : Local.Levels) (U d g lam β t : ℝ) (n k : ℕ) :=
  ∃ γ w s, |γ| ≤ 0.400 ∧ Crown.Setting (β*g^2*Local.J l U d)
    (β*g^2*Local.anis l U d) w s γ ∧
    Panel c G β g ((Local.m0 l * s)^2) (lam^2 * Local.J l U d * s^2) t n k

include h hg ht h₁ h₂ in
theorem uniform :
    ∀ᶠ n in atTop, ∀ k, Range n r m k →
      Gauge c (neutral P r m q) P.l P.U P.d P.g P.lam P.β t₁ n k := by
  filter_upwards [saddle h hg ht,eventually_ge_atTop 53760000,
    all_widths (expense P r m q) (bound c) (capacity c) h₁,
    (River.allowance_zero (expense P r m q) (2*bound c)).eventually (ge_mem_nhds h₁)]
    with n hn hbig hu he
  intro k hk
  obtain ⟨s,hs,hw,hb⟩ := hn k hk
  have hv := hu _ hw.rate (width_range hw.large hw.ok.setting hw.lambda hw.lambda').2.1
  rw [← fixed P σ s r m q] at he hv
  exact ⟨s,σ,(vary P σ s).r,hs,hw.ok.setting,
    panel hw hk hb (unshift _ _ _ _) h₁ h₂ he hbig hv⟩

end Tide

end Track
end Plaquette
