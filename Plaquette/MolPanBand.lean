module

public import Plaquette.MolPanControl
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The full joint series controls pair and twist measurements simultaneously. -/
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

namespace Window
include h
theorem together (ha : AllAt P c r m n A₀ L₀ ε z₀) :
    MassControl P r m c n (bound c) (index P c z₀) ε := by
  obtain ⟨hA,he,hz,j,hj,ht⟩ := ha
  obtain ⟨_,hu,hl⟩ := h.natural_range hz
  have hs := h.initial hA
  have hk := Seam.grand n r m
  constructor
  · refine close_all hl hu zero_le_one (by positivity)
      (closed_ratio_tail _ _ _ hk h.e.le) (fun w hw => (h.both w hw).1) ?_
    intro w hw
    have hp := packet_fair hA.1 h.rate
    have hg := (ht 0 0 w _ (hj _ hw) (Or.inl rfl) hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2 rfl
    have hc := h.free_error hA w
    rw [← one_mul (Seam.scale _ _ _ _ * _)] at hc
    exact Horizon.physical zero_le_one (by positivity) hg hs hc
  intro x y hd i k
  refine close_all hl hu (scaleD_pos h.ok).le (by norm_num)
    (pair_ratio_tail _ _ _ hk h.e.le _ _ _ _) (fun w hw => (h.both w hw).2 x y i k) ?_
  obtain ⟨H,hf,hp⟩ := hA.2.2 x y (by intro e; simp [e,R_zero] at hd) i k
  intro w hw
  have hv := packet_fair hf h.rate
  have hg := (ht x y w _ (hj _ hw) (Or.inr hd) hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2).1
  exact Horizon.physical (scaleD_pos h.ok).le (by norm_num) hg hs (h.marked_error hf hp w)

theorem full_range :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧
    ∀ᶠ n in atTop, ∃ K, (c:ℝ) ≤ K ∧ K ≤ bound c ∧ 1344000 ≤ K ∧
      MassControl P r m c n (bound c) K (E n) := by
  obtain ⟨E,h₁,h₂,h₃⟩ := tuning h.rate
  refine ⟨E,h₁,h₂,?_⟩
  filter_upwards [h₃] with n hn
  obtain ⟨A,L,z,ha⟩ := h.all_at (h₂ n) hn
  obtain ⟨hl,hu,hh⟩ := h.natural_range ha.2.2.1
  exact ⟨_,hl,hu,hh,h.together ha⟩

end Window

end Track
end Mol
end Plaquette
