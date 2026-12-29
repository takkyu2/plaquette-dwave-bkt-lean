module

public import Plaquette.MolSapIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The pressure is continuously differentiable at every interior charge field. -/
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

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

include Z₀ in
theorem charged_uniform :
    Bough.Uniform (· ∈ Metric.ball P.γ δ₀) (fun n => deriv (chargedPressure P σ n r m c)) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels Z₀.valid.ok)
  have hd : 0 < densityFactor r m := by unfold densityFactor; have := pop_pos (Label m); positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((large (expense P r m c) r m).and (Rain.stage Z₀.valid.rate))
  intro ε hε
  filter_upwards [eventually_ge_atTop N,bulk_uniform Z₀ hf (ε*densityFactor r m) (by positivity)]
    with n hn hu j hj x hx
  rw [Metric.mem_ball,Real.dist_eq] at hx
  obtain ⟨h₁,h₂⟩ := hN _ hn
  obtain ⟨h₃,h₄⟩ := hN _ (hn.trans hj)
  rw [slope_balance Z₀ hf hx h₁ h₃ h₂ h₄,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
  exact hu j hj x hx

def FullProfile (P : Tuning) (σ : ℝ) (r m : ℕ) (c : ℝ) (V : ℝ → ℝ) :=
  ∀ x, |x| ≤ 201/500 → Tendsto (fun n => normalized P σ n r m c x) atTop (𝓝 (V x))

include h in
theorem full_profile : ∃ V, FullProfile P σ r m c V := by
  have hh : ∀ x, ∃ v, |x| ≤ 201/500 →
      Tendsto (fun n => normalized P σ n r m c x) atTop (𝓝 v) := by
    intro x
    by_cases hx : |x| ≤ 201/500
    · obtain ⟨v,hv⟩ := point h hx
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun he => (hx he).elim⟩
  choose V hV using hh
  exact ⟨V,hV⟩

variable {V : ℝ → ℝ}

include Z₀ in
theorem locally_smooth (hv : FullProfile P σ r m c V) :
    DifferentiableAt ℝ V P.γ ∧ ContinuousAt (deriv V) P.γ := by
  have hh (x : ℝ) (hx : x ∈ Metric.ball P.γ δ₀) : |x| ≤ 201/500 := by
    rw [Metric.mem_ball,Real.dist_eq] at hx
    exact (Z₀.near _ (by linarith [Z₀.base])).1
  refine (charged_uniform Z₀).smooth (v:=fun n => chargedPressure P σ n r m c) Metric.isOpen_ball ?_
    ?_ (Metric.mem_ball_self Z₀.base)
  · filter_upwards [large (expense P r m c) r m] with n hn x hx
    exact differentiable_charge Z₀.valid hn (hh x hx)
  intro x hx
  have he := lost (u:=fun _ => x) Z₀.valid (Eventually.of_forall fun _ => hh x hx)
  simpa only [chargedPressure,sub_add_cancel,zero_add] using he.add (hv x (hh x hx))

include h in
theorem smooth_interior (hv : FullProfile P σ r m c V) (hx : |s| < 201/500) :
    DifferentiableAt ℝ V s ∧ ContinuousAt (deriv V) s := by
  obtain ⟨δ,K,M,L,hz⟩ := Rain.zone (Rain.shifted h hx.le) hx
  exact locally_smooth hz hv

end Tide
end Track
end Mol
end Plaquette
