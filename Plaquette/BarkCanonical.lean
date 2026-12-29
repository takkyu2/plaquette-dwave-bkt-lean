module

public import Plaquette.RootVariable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A unique thermodynamic twist stiffness in every canonical sequence at fixed limiting filling. -/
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

open Horizon

variable {j : ℕ → ℕ}

include h in
theorem canonical_limit (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ)) (hl : 0.56 ≤ ρ) (hu : ρ ≤ 0.94) :
    Stem.Limit (fun n => stiffness (neutral P r m q) n (some (j n)) P.β false) := by
  obtain ⟨s,hs,a,ha,hv⟩ := path h hg ht hd hl hu
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let S (n D : ℕ) := Stem.signal (Track.width (vary P σ s) c) D
    (family h.length B.population P σ f n (a n))
  have hx := Rain.shifted h (in_range hs)
  refine Stem.limit (S:=S) h.cell_count h.e (varying_limit h hf hs ha) ?_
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
  exact ⟨_,hl',hu',hsm,response hw hh.1 hh.2.2 (unshift _ _ _ _) h₁ h₂ he hl' hu' hc false⟩

end Tide
end Track
end Plaquette
