module

public import Plaquette.PanControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The angular comparison with growing harmonic range applied to the electron trace, before any volume limit. -/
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

namespace Window
include h
theorem together (ha : AllAt P c r m q n A₀ L₀ ε z₀) :
    MassControl P r m q n (bound c) (index P c z₀) ε := by
  obtain ⟨hA,he,hz,j,hj,ht⟩ := ha
  obtain ⟨_,hu,hl⟩ := h.natural_range hz
  have hs := h.initial hA
  have hk := Odd.grand n r m
  constructor
  · refine close_all hl hu zero_le_one (by positivity)
      (closed_ratio_tail _ _ _ hk h.e.le) (fun w hw => (h.both w hw).1) ?_
    intro w hw
    have hp := packet_fair hA.1 h.rate
    have hg := (ht 0 0 w _ (hj _ hw) (Or.inl rfl) hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2 rfl
    have hc := h.free_error hA w
    rw [← one_mul (Odd.scale _ _ _ _ * _)] at hc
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
      MassControl P r m q n (bound c) K (E n) := by
  obtain ⟨E,h₁,h₂,h₃⟩ := tuning h.rate
  refine ⟨E,h₁,h₂,?_⟩
  filter_upwards [h₃] with n hn
  obtain ⟨A,L,z,ha⟩ := h.all_at (h₂ n) hn
  obtain ⟨hl,hu,hh⟩ := h.natural_range ha.2.2.1
  exact ⟨_,hl,hu,hh,h.together ha⟩

end Window

end Track
end Plaquette
