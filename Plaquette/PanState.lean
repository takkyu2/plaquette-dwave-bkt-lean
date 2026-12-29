module

public import Plaquette.LaceMass
public import Plaquette.JadeAcross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pair correlations and twist response on the same sequence of boxes, uniform up to the diameter. -/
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

def Measured (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (β g α u : ℝ) :=
  0 < slow c ∧ 1/144 < α ∧ α ≤ 1/4 ∧ 2 ≤ u ∧ u ≤ 111 ∧
  ∀ t : ℝ, 0 < t → t ≤ 1/1000 →
  ∀ᶠ n in atTop, Regional c G β g u n ∧
    ∃ K, (c:ℝ) ≤ K ∧ K ≤ bound c ∧
      1999/2000 * (β * ((c:ℝ)*g^2*u)) ≤ K ∧ K ≤ 2001/2000 * (β * ((c:ℝ)*g^2*u)) ∧
      Compared G β α K t n ∧ SpinWave.Controls G none β n K (4*t) ∧ Across c G β α K n

include h in
theorem Window.measured :
    Measured c (hub P r m q) P.β P.g (scaleD P) (strength P) := by
  have hp := h.cell_count
  refine ⟨by unfold slow;positivity,h.weight,h.max_weight,h.strength_range.1,h.strength_range.2,?_⟩
  intro t ht hu
  obtain ⟨E,he,he',hs⟩ := tuning h.rate
  filter_upwards [eventually_ge_atTop 53760000,hs,Horizon.prepare (expense P r m q) (bound c) (scaleD_pos h.ok) he he' ht]
    with n h₀ hn hv
  obtain ⟨A,L,z,ha⟩ := h.all_at (he' n) hn
  have hz := ha.2.2.1
  obtain ⟨hl,hr,hk⟩ := h.natural_range hz
  have hd := h.compare ht hu hk hv (h.together ha)
  refine ⟨h.region hu hz hd,_,hl,hr,?_,?_,hd,
    SpinWave.test_bound hv ht (by linarith) hk (h.together ha).1 (Odd.grand n r m),h.across h₀ hd hl hr⟩
  · rw [← h.factor,index]
    linarith only [(Track.corrected_range h.rate hz).1]
  rw [← h.factor,index]
  linarith only [(Track.corrected_range h.rate hz).2]

def Details (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (l : Local.Levels) (U d g lam γ β : ℝ) :=
  ∃ w s, Crown.Setting (β*g^2*Local.J l U d) (β*g^2*Local.anis l U d) w s γ ∧
    Measured c G β g ((Local.m0 l * s)^2) (lam^2 * Local.J l U d * s^2)

end Track
end Plaquette
