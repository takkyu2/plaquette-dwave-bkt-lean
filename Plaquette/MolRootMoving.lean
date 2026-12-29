module

public import Plaquette.MolRootProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control the projected pressure even along a moving field sequence. -/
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

variable {u : ℕ → ℝ} {ψ : ℕ → ℕ}
include h in
theorem lost (hu : ∀ᶠ n in atTop, |u n| ≤ 201/500) :
    Tendsto (fun n => protectedLog (vary P σ (u n)) n r m c -
      normalized P σ n r m c (u n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have he := (tendsto_const_nhds (x:=projectCost (expense P r m c))).div_atTop
    ((grows r m).const_mul_atTop (by norm_num : (0:ℝ) < 28))
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
  filter_upwards [large (expense P r m c) r m,hu] with n hn ht
  have hp := size_pos n r m
  change |protectedLog (vary P σ (u n)) n r m c - normalized P σ n r m c (u n)| ≤
    projectCost (expense P r m c)/(28*size n r m)
  rw [protectedLog,normalized,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 28*size n r m)]
  have hb := project_error (Rain.shifted h ht) (hn.shift σ (u n))
  rw [fixed] at hb
  exact div_le_div_of_nonneg_right hb (by positivity)

include h in
theorem point (hx : |s| ≤ 201/500) :
    Stem.Limit (fun n => normalized P σ n r m c s) := by
  obtain ⟨z,hz⟩ := protected_limit (Rain.shifted h hx)
  have he := lost (u:=fun _ => s) h (Eventually.of_forall fun _ => hx)
  exact ⟨z,by simpa only [sub_sub_cancel,sub_zero] using hz.sub he⟩

include h in
theorem moving (hu : ∀ᶠ n in atTop, |u n| ≤ 201/500) (hψ : StrictMono ψ)
    (ht : Tendsto (u ∘ ψ) atTop (𝓝 s))
    (hx : Tendsto (fun n => normalized P σ n r m c s) atTop (𝓝 v)) :
    Tendsto (fun j => protectedLog (vary P σ (u (ψ j))) (ψ j) r m c) atTop (𝓝 v) := by
  have he : Tendsto (fun j => normalized P σ (ψ j) r m c (u (ψ j)) -
      normalized P σ (ψ j) r m c s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun j => regularity h (ψ j) _ s) ?_
    simpa only [Function.comp_def,sub_self,abs_zero,mul_zero] using
      ((ht.sub_const s).abs.const_mul (slope P))
  have hh := ((lost h hu).comp hψ.tendsto_atTop).add (he.add (hx.comp hψ.tendsto_atTop))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh

end Tide
end Track
end Mol
end Plaquette
