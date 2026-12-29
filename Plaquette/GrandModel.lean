module

public import Plaquette.GrandPhase
public import Plaquette.ScaledHot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The very same Hamiltonian has a positive-temperature superfluid window and a high-temperature normal window. -/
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

theorem Provision.phase (B : Provision c r m q) (hc : mega^2 ≤ (c:ℝ)) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hq : 4*q = (r+1)*c)
    (hl : Local.Matches l U d) (hg : 0 < g) (hg' : g ≤ B.cutoff)
    (hlam : 9/10 ≤ lam) (hlam' : lam ≤ 11/10) (hγ : |γ| ≤ 201/500) (hβ : 0 < β)
    (hb : 1 ≤ β*g^2) (hb' : β*g^2 ≤ 2) :
    BKT c r m q (model r m q U d g lam (Local.potential l U d g γ)) β g := by
  obtain ⟨w,s,hs⟩ := Crown.settings hl hb hb' hγ
  let P : Tuning := ⟨l,U,d,γ,lam,β,g,s,B.p⟩
  have hl' : |lam| ≤ 2 := by rw [abs_of_nonneg (by linarith)];linarith
  have ht : Regular P (Label m) (ShiftSet q) B.δ B.R₀ w :=
    B.prepared.regular hl hs hl' hg.le (le_min_iff.mp hg').1 hβ.le hb hb'
  have hw : Window P B w := ⟨hc,hr,hN,hq,hlam,hlam',hg',hβ,rfl,ht⟩
  exact hw.phase

def Normal (r m q : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β : ℝ) :=
  (∀ (n : ℕ) (x y : Site n),
    (∀ i j, |corr G none β (corner r i) (corner r j) x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
    |avgCorr G (corner r) none β x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
  ∀ i, Tendsto (fun n => stiffness G n none β i) atTop (𝓝 0)

def Applies (c r m q : ℕ) :=
  2*q+1 < m+1 ∧ ∃ g₀ b₀ : ℝ, 0 < g₀ ∧ 0 < b₀ ∧ b₀ < 1 ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ l : Local.Levels, Local.Matches l U d ∧ ∀ g lam γ : ℝ,
      0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → |γ| ≤ 201/500 →
      let G := model r m q U d g lam (Local.potential l U d g γ)
      ∀ β : ℝ, 0 < β → (1 ≤ β*g^2 → β*g^2 ≤ 2 → BKT c r m q G β g) ∧
        (β*g^2 ≤ b₀ → Normal r m q G β)

theorem Provision.applies (B : Provision c r m q) (hc : mega^2 ≤ (c:ℝ)) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hq : 4*q = (r+1)*c) :
    Applies c r m q := by
  refine ⟨B.population,B.cutoff,min (Square.threshold r m q) (1/2),B.positive,
    lt_min (Square.threshold_pos ..) (by norm_num),lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  intro U d hu hU hd hD
  obtain ⟨_,l,hl,hhot⟩ := square_normal r m q U d hu hU hd hD
  refine ⟨l,hl,?_⟩
  intro g lam γ hg ht h₁ h₂ hγ G β hβ
  refine ⟨B.phase hc hr hN hq hl hg ht h₁ h₂ hγ hβ,?_⟩
  intro hb
  have hh := hhot g lam γ β hg.le (by rw [abs_of_nonneg (by linarith)];exact h₂) hγ hβ
    (le_min_iff.mp hb).1
  exact ⟨hh.1,hh.2.2⟩

end Track
end Plaquette
