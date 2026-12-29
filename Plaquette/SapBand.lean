module

public import Plaquette.SapOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An explicit equation of state from two short pressure increments. -/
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

variable (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)

def drift (P : Tuning) (x y : ℝ) := slope P * (y-x) * (6+2*(x+y))/16

include h hg ht in
theorem inc_upper (n : ℕ) (hx : |s| ≤ 201/500) (hy : |s'| ≤ 201/500) :
    normalized P σ n r m q s' - normalized P σ n r m q s ≤ drift P s s' + 1/80000 := by
  have he := (abs_le.mp (thin (Rain.shifted h hx) hg ht n)).1
  have hf := (abs_le.mp (thin (Rain.shifted h hy) hg ht n)).2
  have hp := size_pos n r m
  rw [normalized,normalized,← sub_div,div_le_iff₀ (by positivity),drift]
  linarith only [he,hf,move P σ s s' n r m]

include h hv hg ht in
theorem limiting_upper (hx : |s| ≤ 201/500) (hy : |s'| ≤ 201/500) :
    V s' - V s ≤ drift P s s' + 1/80000 :=
  le_of_tendsto ((hv s' hy).sub (hv s hx)) (Eventually.of_forall fun n => inc_upper h hg ht n hx hy)

include h hv hg ht in
theorem density_error (hx : s ∈ fieldBand) :
    |grandDensity P V s - (3+2*s)/4| < 0.0012 := by
  have ha := in_range hx
  have hl : |s-0.002| ≤ 201/500 := by rcases hx with ⟨h₁,h₂⟩;rw [abs_le];constructor <;> linarith
  have hu : |s+0.002| ≤ 201/500 := by rcases hx with ⟨h₁,h₂⟩;rw [abs_le];constructor <;> linarith
  have hp := slope_ge h
  have hp' : 0 < slope P := by linarith
  have he := limiting_upper h hv hg ht ha hl
  have hf := limiting_upper h hv hg ht ha hu
  unfold drift at he hf
  rw [abs_lt,grandDensity]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp']
    linarith only [he,tangent h hv hx hl,hp]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp']
  linarith only [hf,tangent h hv hx hu,hp]

include h hv hg ht in
theorem covers (hl : 0.56 ≤ ρ) (hu : ρ ≤ 0.94) :
    ∃! s, s ∈ fieldBand ∧ grandDensity P V s = ρ := by
  have hl' : (-0.400:ℝ) ∈ fieldBand := ⟨le_rfl,by norm_num⟩
  have hu' : (0.400:ℝ) ∈ fieldBand := ⟨by norm_num,le_rfl⟩
  have ha := (abs_lt.mp (density_error h hv hg ht hl')).2
  have hb := (abs_lt.mp (density_error h hv hg ht hu')).1
  have hr : ρ ∈ Set.Icc (grandDensity P V (-0.400)) (grandDensity P V 0.400) :=
    ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hl'.2 (continuous_density h hv) hr
  exact ⟨s,⟨hs,he⟩,fun y hy => (strict_density h hv).injOn hy.1 hs (hy.2.trans he.symm)⟩

end Tide
end Track
end Plaquette
