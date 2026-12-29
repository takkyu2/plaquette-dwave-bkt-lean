module

public import Plaquette.LumenCanonical
public import Plaquette.SillHot
public import Plaquette.BarkCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical BKT bounds for the repulsive four-site Hubbard array at every density in the stated interval. -/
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

def Certified (D₀ c r m q : ℕ) :=
  2*q+1 < m+1 ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ l : Local.Levels, Local.Matches l U d ∧ ∀ g lam : ℝ,
      0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 →
      let G := model r m q U d g lam 0
      ∀ β : ℝ, 0 < β →
        (1 ≤ β*g^2 → β*g^2 ≤ 2 → Cold D₀ c G β g ∧ Detail c G l U d g lam β ∧
          ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ,
            Tendsto (filling r m j) atTop (𝓝 ρ) →
            Stem.Limit (fun n => stiffness G n (some (j n)) β false) ∧
            Result.Resolved G (corner r) (fun n => some (j n)) β) ∧
        (β*Plaquette.budget G ≤ 1/1048576 → Hot G β) ∧
        (β*g^2 ≤ Square.threshold r m q → Hot G β)

theorem certified (B : Provision c r m q) (hc : mega^2 ≤ (c:ℝ)) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hq : 4*q = (r+1)*c)
    (ht : Thick c r m q) {D₀ : ℕ} (hD₀ : Reached D₀ r m) : Certified D₀ c r m q := by
  refine ⟨B.population,min B.cutoff (Hydro.cap (Label m)),lt_min B.positive (Hydro.cap_pos _),?_⟩
  intro U d hu hU hd hD
  obtain ⟨l,hl⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  refine ⟨l,hl,?_⟩
  intro g lam hg hg' h₁ h₂ G β hβ
  refine ⟨?_,hot hβ,fun hh => scaled_hot hl (by rw [abs_of_nonneg (by linarith : 0 ≤ lam)];linarith)
    hg.le hβ hh 0⟩
  intro hb hb'
  obtain ⟨w,s,hs⟩ := Crown.settings hl hb hb' (γ:=0) (by norm_num)
  obtain ⟨hcut,hcap⟩ := le_min_iff.mp hg'
  let P : Tuning := ⟨l,U,d,0,lam,β,g,s,B.p⟩
  have hv : Regular P (Label m) (ShiftSet q) B.δ B.R₀ w :=
    B.prepared.regular hl hs (by rw [abs_of_nonneg (by linarith : 0 ≤ lam)];linarith)
      hg.le (le_min_iff.mp hcut).1 hβ.le hb hb'
  have hw : Window P B w := ⟨hc,hr,hN,hq,h₁,h₂,hcut,hβ,rfl,hv⟩
  have he : Detail c G l U d g lam β := fun _ h₁ h₂ => uniform hw hcap ht h₁ h₂
  refine ⟨Cold.of_detail hc hg hD₀ he,he,?_⟩
  intro ρ hl₀ hu₀ j hj
  have hdens : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ) :=
    hj.congr fun n => by rw [filling,density,sites_eq]
  exact ⟨canonical_limit hw hcap ht hdens hl₀ hu₀,canonical_resolved hw hcap ht hdens hl₀ hu₀⟩

theorem for_reached {D₀ : ℕ} (hD : ∀ r m, Reached D₀ r m) :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Certified D₀ c (4*k+3) m ((k+1)*c) := by
  filter_upwards [Track.suitable] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (Track.capacity_big hc))
  filter_upwards [eventually_ge_atTop N] with k hk
  filter_upwards [Track.provisions hc (4*k+3) ((k+1)*c),thick c (4*k+3) ((k+1)*c)]
    with m hm ht
  obtain ⟨B⟩ := hm
  exact certified B hc (by omega) (hN _ (by omega)) (by ring) ht (hD _ _)

end Tide
end Track
namespace Square
open Track Tide Filter Topology

/-- Exact integer electron count with arbitrary parity, no chemical potential.
The power estimates hold simultaneously at all distinct nodes of the torus. -/
theorem canonical_bkt :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Tide.Certified 0 c (4*k+3) m ((k+1)*c) :=
  Tide.for_reached Tide.reached

end Square
end Plaquette
