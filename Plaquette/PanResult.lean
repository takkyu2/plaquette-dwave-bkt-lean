module

public import Plaquette.LumenGrand
public import Plaquette.ElbowFixed
public import Plaquette.PanState
public import Plaquette.BarkGrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit uniform bounds for the positive-temperature window, with all microscopic choices made before the volume. -/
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

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

def Statement (c r m q : ℕ) :=
  2*q+1 < m+1 ∧ ∃ g₀ b₀ : ℝ, 0 < g₀ ∧ 0 < b₀ ∧ b₀ < 1 ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ l : Local.Levels, Local.Matches l U d ∧ ∀ g lam γ : ℝ,
      0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → |γ| ≤ 201/500 →
      let G := model r m q U d g lam (Local.potential l U d g γ)
      ∀ β : ℝ, 0 < β →
        (1 ≤ β*g^2 → β*g^2 ≤ 2 → BKT c r m q G β g ∧ Details c G l U d g lam γ β ∧
          Stem.Limit (fun n => stiffness G n none β false) ∧
          Result.Resolved G (corner r) (fun _ => none) β) ∧
        (β*g^2 ≤ b₀ → Normal r m q G β)

theorem Provision.statement (B : Provision c r m q) (hc : mega^2 ≤ (c:ℝ)) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hq : 4*q = (r+1)*c) :
    Statement c r m q := by
  refine ⟨B.population,B.cutoff,min (Square.threshold r m q) (1/2),B.positive,
    lt_min (Square.threshold_pos ..) (by norm_num),lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  intro U d hu hU hd hD
  obtain ⟨_,l,hl,hhot⟩ := square_normal r m q U d hu hU hd hD
  refine ⟨l,hl,?_⟩
  intro g lam γ hg ht h₁ h₂ hγ G β hβ
  have hl' : |lam| ≤ 11/10 := by rw [abs_of_nonneg (by linarith)];exact h₂
  constructor
  · intro hb hb'
    obtain ⟨w,s,hs⟩ := Crown.settings hl hb hb' hγ
    let P : Tuning := ⟨l,U,d,γ,lam,β,g,s,B.p⟩
    have hv : Regular P (Label m) (ShiftSet q) B.δ B.R₀ w :=
      B.prepared.regular hl hs (hl'.trans (by norm_num)) hg.le (le_min_iff.mp ht).1 hβ.le hb hb'
    have hw : Window P B w := ⟨hc,hr,hN,hq,h₁,h₂,ht,hβ,rfl,hv⟩
    exact ⟨hw.phase,⟨w,s,hs,hw.measured⟩,hw.stiffness_limit,hw.resolved⟩
  intro hb
  have hh := hhot g lam γ β hg.le hl' hγ hβ (le_min_iff.mp hb).1
  exact ⟨hh.1,hh.2.2⟩

end Track

namespace Square
open Track Filter Topology

/-- Algebraic bounds through the diameter, a common running winding width, quantitative
equilibrium stiffness, and high-temperature exponential decay in the grand-canonical subdivided four-site array. -/
theorem quantitative_bkt :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Track.Statement c (4*k+3) m ((k+1)*c) := by
  filter_upwards [Track.suitable] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (Track.capacity_big hc))
  filter_upwards [eventually_ge_atTop N] with k hk
  filter_upwards [Track.provisions hc (4*k+3) ((k+1)*c)] with m hm
  obtain ⟨B⟩ := hm
  exact B.statement hc (by omega) (hN _ (by omega)) (by ring)

end Square
end Plaquette
