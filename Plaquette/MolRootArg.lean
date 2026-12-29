module

public import Plaquette.MolRootMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A unique infinite-volume conjugate field for each density, from strict convexity. -/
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

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

def fieldBand := Set.Icc (-0.400:ℝ) 0.400

def minimumAt (V : ℝ → ℝ) (b ρ x : ℝ) :=
  ∀ y ∈ fieldBand, V x - ρ/2*b*x ≤ V y - ρ/2*b*y

def Profile (P : Tuning) (σ : ℝ) (r m : ℕ) (c : ℝ) (V : ℝ → ℝ) :=
  ∀ x ∈ fieldBand, Tendsto (fun n => normalized P σ n r m c x) atTop (𝓝 (V x))

theorem in_range {x : ℝ} (hx : x ∈ fieldBand) : |x| ≤ 201/500 :=
  (abs_le.mpr hx).trans (by norm_num)

include h in
theorem has_profile : ∃ V, Profile P σ r m c V := by
  have hh : ∀ x, ∃ v, x ∈ fieldBand →
      Tendsto (fun n => normalized P σ n r m c x) atTop (𝓝 v) := by
    intro x
    by_cases hx : x ∈ fieldBand
    · obtain ⟨v,hv⟩ := point h (in_range hx)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun he => False.elim (hx he)⟩
  choose V hV using hh
  exact ⟨V,hV⟩

include h in
theorem one_min {V : ℝ → ℝ} (hv : Profile P σ r m c V) (hx : s ∈ fieldBand) (hy : s' ∈ fieldBand)
    (hu : minimumAt V (slope P) ρ s) (hw : minimumAt V (slope P) ρ s') : s = s' := by
  obtain ⟨v,hp,hc⟩ := strict h
  let z := 1/2*s + 1/2*s'
  have hz : z ∈ fieldBand := by
    obtain ⟨h₁,h₂⟩ := hx
    obtain ⟨h₃,h₄⟩ := hy
    constructor <;> unfold z <;> linarith
  have he : V z - v/2*z^2 ≤ 1/2*(V s-v/2*s^2)+1/2*(V s'-v/2*s'^2) := by
    refine le_of_tendsto_of_tendsto ((hv _ hz).sub_const _) ((((hv _ hx).sub_const _).const_mul _).add
      (((hv _ hy).sub_const _).const_mul _)) ?_
    filter_upwards [hc] with n hn
    exact hn.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  by_contra ht
  have hd := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  have h₁ := hu z hz
  have h₂ := hw z hz
  unfold z at *
  linarith only [hd,he,h₁,h₂]

end Tide
end Track
end Mol
end Plaquette
