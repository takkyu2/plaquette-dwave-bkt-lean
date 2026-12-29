module

public import Plaquette.PanAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform calibration of the physical pair stiffness in units of C g². -/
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

def strength (P : Tuning) := P.lam^2 * Local.J P.l P.U P.d * P.r^2

namespace Window
include h
theorem strength_range : 2 ≤ strength P ∧ strength P ≤ 111 := by
  have h₁ : 0 ≤ P.lam := by linarith [h.lambda]
  have h₂ := h.ok.matchL.exchange.1
  have h₃ : 0 ≤ Local.J P.l P.U P.d := by linarith
  have h₄ := h.ok.setting.radial
  have h₅ : 0 ≤ P.r := by linarith
  have h₆ := h.ok.matchL.J_upper
  have h₇ := h.ok.setting.lt
  have h₈ := h.lambda
  have h₉ := h.lambda'
  unfold strength
  constructor
  · refine le_trans (b:=(9/10:ℝ)^2 * 38 * (0.28)^2) (by norm_num) ?_
    gcongr
  refine le_trans (b:=(11/10:ℝ)^2 * 364 * (1/2)^2) ?_ (by norm_num)
  gcongr

theorem factor :
    2*width P c^2 = P.β * ((c:ℝ)*P.g^2 * strength P) := by
  rw [(width_range h.large h.ok.setting h.lambda h.lambda').2.2,squareSize,strength,
    Tuning.jxy,Tuning.b]
  ring

theorem calibrated (ht : t ≤ 1/1000) (hz : z₀ ∈ Theta.interval (width P c))
    (hp : Compared (hub P r m q) P.β (scaleD P) (index P c z₀) t n) (i : Bool) :
    99/100 * ((c:ℝ)*P.g^2 * strength P) ≤ stiffness (hub P r m q) n none P.β i ∧
    stiffness (hub P r m q) n none P.β i ≤ 101/100 * ((c:ℝ)*P.g^2 * strength P) := by
  obtain ⟨_,_,hk⟩ := h.natural_range hz
  have hv := variance_pos (K:=index P c z₀) (by linarith)
  have hu := variance_near hk
  have hm : 1999/1000 * width P c^2 ≤ index P c z₀ ∧
      index P c z₀ ≤ 2001/1000 * width P c^2 := Track.corrected_range h.rate hz
  have hh := mul_le_mul_of_nonneg_right ht hv.le
  have hq := abs_le.mp (hp.1 i)
  constructor <;> apply (mul_le_mul_iff_of_pos_left h.e).mp <;>
    linarith only [hq.1,hq.2,hh,hu.1,hu.2,h.factor,hm.1,hm.2,sq_nonneg (width P c)]

end Window

end Track
end Plaquette
