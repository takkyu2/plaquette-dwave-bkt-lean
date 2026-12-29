module

public import Plaquette.MolJadeClose
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Single gain estimate and two power bounds on the entire torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

def chart (c : ℝ) (K α : ℝ) (x y : Site n) (s : ℝ) :=
  (52/100*α ≤ gain K x y*s ∧ gain K x y*s ≤ 111/100*α) ∧
  1/520 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧ s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c)

theorem chart_of (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c)
    (hm : 1/256 < α) (hn : α ≤ 1/4) {s : ℝ}
    (hs : 52/100*α ≤ gain K x y * s ∧ gain K x y * s ≤ 111/100*α) :
    chart c K α x y s := by
  obtain ⟨ha,hb⟩ := scaled hc hl hu x y
  have hp := gain_pos K x y
  refine ⟨hs,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/520)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith [hs.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← div_eq_mul_inv,le_div_iff₀ hp];linarith [hs.2]

include h in
theorem Window.whole {t : ℝ} (hn : 53760000 ≤ n)
    (hc : Compared (hub P r m c) P.β (scaleD P) K t n)
    (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (hne : x ≠ y) (i j : Copy m) :
    chart c K (scaleD P) x y (corr (hub P r m c) none P.β (corner r i) (corner r j) x y) := by
  apply chart_of h.cell_count hl hu h.weight h.max_weight
  have hp := scaleD_pos h.ok
  rcases le_total 13440000 (R (x-y)) with hd|hd
  · obtain ⟨h₁,h₂⟩ := hc.2 x y hd i j
    exact ⟨(show 52/100*scaleD P ≤ 89/100*scaleD P by linarith).trans h₁,h₂⟩
  obtain ⟨ha,hb⟩ := h.near_pair hc hl hn hne hd i j
  have hg := gain_tiny h.large hl (hd.trans (by decide))
  exact ⟨ha.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 52/100*scaleD P).trans ha)
    (short_gain (h.cell_count.trans_le hl) _ _)),
    (mul_le_mul_of_nonneg_left hb (gain_pos ..).le).trans
    ((mul_le_mul_of_nonneg_right hg hp.le).trans (by linarith))⟩

end Track
end Mol
end Plaquette
