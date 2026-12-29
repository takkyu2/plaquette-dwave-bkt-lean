module

public import Plaquette.RingProbe
public import Plaquette.BarkGrand
public import Plaquette.BarFine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The fixed probe gives a quantitative grand-canonical reference width. -/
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

def theory (P : Tuning) (c : ℕ) := P.β * ((c:ℝ)*P.g^2*strength P)

theorem fixed_signature (hf : Fresh f P.p)
    (hu : ∀ D, Tendsto (fun n => Stem.signal (Track.width P c) D
      (activity (n:=n) h.length B.population (fun _ => f) P)) atTop (𝓝 (u D))) :
    ∃ K, 0 < K ∧ |K-theory P c| ≤ (theory P c)⁻¹ ∧ Stem.Signature u K ∧
      Tendsto (fun n => stiffness (hub P r m q) n none P.β false)
        atTop (𝓝 (PairLimit.variance K/P.β)) := by
  let A (n : ℕ) := activity (n:=n) h.length B.population (fun _ => f) P
  let S (n D : ℕ) := Stem.signal (Track.width P c) D (A n)
  let W : Set ℝ := {x | |x-theory P c| ≤ (theory P c)⁻¹}
  have hw : IsClosed W := isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const
  have hb := Rain.reserve h
  have ha (n : ℕ) : Stem.Ready (Track.width P c) (capacity c) (A n) :=
    h.path_ready f hf (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  refine Stem.read_signature (S:=S) h.cell_count h.e hw hu ?_
  intro t ht ht'
  obtain ⟨E,he,he',hw'⟩ := tuning h.rate
  filter_upwards [Stem.few,hw',Horizon.prepare (expense P r m q) (bound c)
    (scaleD_pos h.ok) he he' ht] with n hn hh hv
  obtain ⟨A,L,z,hz,hd⟩ := h.sampled f hf h.rate hb (ha n) hn (he' n) hh
  obtain ⟨hl,hr,hk⟩ := h.natural_range hz.2.2.1
  have hp := h.compare ht (by linarith) hk hv (h.together hz)
  refine ⟨_,⟨hl,hr,hd,(hp.1 false).trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith)
      (PairLimit.variance_pos (h.cell_count.trans_le hl)).le
  change |index P c z - theory P c| ≤ (theory P c)⁻¹
  rw [theory,← h.factor]
  exact Track.fine h.rate hz.2.2.1

end Tide
end Track
end Plaquette
