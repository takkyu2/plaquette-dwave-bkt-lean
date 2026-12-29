module

public import Plaquette.RingGrand
public import Plaquette.BarkCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Prove ensemble equivalence for the helicity modulus at fixed limiting density. -/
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

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

variable {V : ℝ → ℝ} (hv : FullProfile P σ r m q V)

open Horizon
variable {j : ℕ → ℕ} {a : ℕ → ℝ} {u : ℕ → ℝ}

theorem pinned_signature (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ)) (hl : 0.56 ≤ ρ) (hu : ρ ≤ 0.94)
    (hs : s ∈ fieldBand) (hv : FullProfile P σ r m q V) (heq : grandDensity P V s = ρ)
    (hf : Fresh f P.p)
    (hu' : ∀ D, Tendsto (fun n => reading h.length B.population P σ c f s n s D)
      atTop (𝓝 (u D))) (hK : 0 < K) (huK : Stem.Signature u K) :
    Tendsto (fun n => stiffness (neutral P r m q) n (some (j n)) P.β false)
      atTop (𝓝 (PairLimit.variance K/P.β)) := by
  obtain ⟨a,ha,hv⟩ := pinned_path h hv hs hg ht hd heq hl hu
  let S (n D : ℕ) := reading h.length B.population P σ c f s n (a n) D
  let F (n : ℕ) := stiffness (neutral P r m q) n (some (j n)) P.β false
  have hx := Rain.shifted h (in_range hs)
  suffices hh : ∀ t : ℝ, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ J,
      Stem.Measured S F P.β c t n J ∧ J ∈ (Set.univ : Set ℝ) by
    obtain ⟨J,hJ,_,hs',h₀⟩ := Stem.read_signature h.cell_count h.e isClosed_univ
      (moving_reading h hf hs ha hu') hh
    rw [huK.unique hs' hK hJ]
    exact h₀
  intro t h₁ h₂
  filter_upwards [hv,ha.eventually (stays h hs),Stem.few,
    all_widths (expense P r m q) (bound c) (capacity c) h₁,
    (River.allowance_zero (expense P r m q) (2*bound c)).eventually (ge_mem_nhds h₁)]
    with n hh hgood hn hscale he
  have hw := Rain.shifted h hgood.1
  have hprep := hscale _ hw.rate (width_range hw.large hw.ok.setting hw.lambda hw.lambda').2.1
  rw [← fixed P σ (a n) r m q] at he hprep
  obtain ⟨ε,htune,hr⟩ := hprep
  have hp := hr _ hw.weight hw.max_weight
  obtain ⟨A,L,z,hz,hsm⟩ := hw.sampled f hf hx.rate (Rain.reserve hx)
    (ready_family h hf hgood n) hn hp.nonneg htune
  obtain ⟨hl',hu',hk⟩ := hw.natural_range hz.2.2.1
  have hc := hw.compare h₁ (by linarith) hk hp (hw.together hz)
  exact ⟨_,⟨hl',hu',hsm,response hw hh.1 hh.2.2 (unshift _ _ _ _) h₁ h₂ he hl' hu' hc false⟩,Set.mem_univ _⟩

end Tide
end Track
end Plaquette
