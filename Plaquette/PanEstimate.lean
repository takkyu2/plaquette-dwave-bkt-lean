module

public import Plaquette.PanBand
public import Plaquette.SwellObs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Simultaneous estimates for a fixed finite Hamiltonian in every sufficiently large box. -/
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

open PairLimit
variable {t : ℝ}

def Compared (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β α K ε : ℝ) (n : ℕ) :=
  (∀ i, |β*stiffness G n none β i - variance K| ≤ 4*ε*variance K) ∧
  ∀ x y : Site n, 13440000 ≤ R (x-y) → ∀ i j,
    let d := gain K x y * corr G none β (corner r i) (corner r j) x y
    89/100*α ≤ d ∧ d ≤ 111/100*α

namespace Window
include h
theorem compare (ht : 0 < t) (hu : t ≤ 1/1000)
    (hK : 1344000 ≤ K)
    (hv : Ready (expense P r m q) (bound c) (scaleD P) ε t n)
    (hc : MassControl P r m q n (bound c) K ε) :
    Compared (hub P r m q) P.β (scaleD P) K t n :=
  ⟨hv.stiff ht (by linarith) hK hc.1 (Odd.grand n r m) h.e,fun x y hd i j =>
    hv.pair ht hu hK (scaleD_pos h.ok) hc.1 (hc.2 x y hd i j) (Odd.grand n r m)⟩

theorem coherent (ht : 0 < t) (hu : t ≤ 1/1000) :
    ∀ᶠ n in atTop, ∃ K, (c:ℝ) ≤ K ∧ K ≤ bound c ∧ 1344000 ≤ K ∧
      Compared (hub P r m q) P.β (scaleD P) K t n := by
  obtain ⟨E,he,he',hs⟩ := h.full_range
  filter_upwards [hs,Horizon.prepare (expense P r m q) (bound c) (scaleD_pos h.ok) he he' ht]
    with n hn hv
  obtain ⟨K,hl,hr,hk,hc⟩ := hn
  exact ⟨K,hl,hr,hk,h.compare ht hu hk hv hc⟩

theorem weight : 1/144 < scaleD P := by
  rw [scaleD]
  nlinarith [ampD_min h.ok.matchL h.ok.setting]

end Window

end Track
end Plaquette
