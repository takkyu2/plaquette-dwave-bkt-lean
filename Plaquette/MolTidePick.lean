module

public import Plaquette.MolTideLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite-volume real saddle in a fixed compact subinterval of the admissible fields. -/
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

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

namespace Tide
open Angular

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

def Pick (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) (k : ℕ) (s : ℝ) :=
  |s| ≤ 0.400 ∧ IsLocalMin (values P σ n r m c k) s

include h hg ht hn in
theorem exists_pick_on (hk : Range n r m k)
    (hc : Continuous (fun x => zero (vary P σ x) n r m c)) :
    ∃ s, Pick P σ n r m c k s ∧
       IsMinOn (values P σ n r m c k) (Set.Icc (-0.400:ℝ) 0.400) s := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-0.400:ℝ) 0.400) :
      0 < zero (vary P σ x) n r m c :=
    valid_zero (Rain.shifted h (show |x| ≤ 201/500 from
      (abs_le.mpr hx).trans (by norm_num))) (hn.shift σ x)
  have hv : ContinuousOn (values P σ n r m c k) (Set.Icc (-0.400:ℝ) 0.400) :=
    (hc.continuousOn.log (fun x hx => (hp x hx).ne')).sub (by fun_prop)
  obtain ⟨s,hs,hu⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num)) hv
  obtain ⟨hl,hr⟩ := ends h hg ht hn hk
  have h₁ : -0.400 < s := by
    refine hs.1.lt_of_ne ?_
    intro he
    rw [he] at hl
    exact hl.not_ge (hu (by norm_num [Set.mem_Icc]))
  have h₂ : s < 0.400 := by
    refine hs.2.lt_of_ne ?_
    intro he
    rw [← he] at hr
    exact hr.not_ge (hu (by norm_num [Set.mem_Icc]))
  exact ⟨s,⟨abs_le.mpr hs,hu.isLocalMin (Icc_mem_nhds h₁ h₂)⟩,hu⟩

include h hg ht hn in
theorem exists_pick (hk : Range n r m k)
    (hc : Continuous (fun x => zero (vary P σ x) n r m c)) :
    ∃ s, Pick P σ n r m c k s := by
  obtain ⟨s,hs,_⟩ := exists_pick_on h hg ht hn hk hc
  exact ⟨s,hs⟩

def density (n r m k : ℕ) := (k:ℝ)/(14*size n r m)

theorem between {ρ : ℝ} {j : ℕ → ℕ}
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ)) (hl : 0.90 ≤ ρ) (hu : ρ ≤ 1.10) :
    ∀ᶠ n in atTop, Range n r m (j n) := by
  filter_upwards [hd.eventually (ge_mem_nhds (by linarith : ρ < 15.45/14)),
    hd.eventually (le_mem_nhds (by linarith : 12.55/14 < ρ))] with n h₁ h₂
  have hp := size_pos n r m
  rw [density,div_le_iff₀ (by positivity)] at h₁
  rw [density,le_div_iff₀ (by positivity)] at h₂
  exact ⟨by linarith,by linarith⟩

end Tide

end Track
end Mol
end Plaquette
