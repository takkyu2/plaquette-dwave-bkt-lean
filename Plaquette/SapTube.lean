module

public import Plaquette.RootPath
public import Plaquette.SapUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control the pressure family in a neighborhood of each interior chemical field. -/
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

def tubeLine (P : Tuning) (σ : ℝ) (f : ℕ → Copy m) (n : ℕ) (s t : ℝ) :=
  activity (n:=n) hr hm (fun _ => f) (vary P σ (s+t))

include hf Z₀ hs in
theorem tube (n : ℕ) :
    Bough.Tube (Track.width P c) L
      (tubeLine Z₀.valid.length B.population P σ f n s) := by
  refine ⟨fun t _ => ⟨activity_inputs Z₀.valid.length _ _ _ _,
    time_even Z₀.valid.length B.population _,
    Primal.symmetric Z₀.valid.length B.population (physical n r m) _ f⟩,?_⟩
  exact Z₀.cost _ hs (fun _ => hf)

include hf Z₀ in
theorem bulk_uniform :
    Bough.Uniform (fun x => |x-P.γ| < δ₀)
      (Bough.slope (Track.width P c) (tubeLine Z₀.valid.length B.population P σ f)) := by
  refine Bough.derivative_limit Z₀.valid.rate Z₀.half.1 ?_
    (Eventually.of_forall fun n _ he => tube Z₀ hf he n)
  exact fun _ _ _ _ _ _ _ => Graft.square Z₀.valid.length B.population _ f

def chargedPressure (P : Tuning) (σ : ℝ) (n r m q : ℕ) (x : ℝ) :=
  protectedLog (vary P σ x) n r m q

theorem zero_differentiable (P : Tuning) (σ : ℝ) (n r m q : ℕ) :
    ContDiff ℝ 1 (fun x => zero (vary P σ x) n r m q) := by
  have h := (analytic (vary P σ 0) q (1:Matter n r m) true 0).contDiff (n:=1)
  have he : ContDiff ℝ 1 (fun x : ℝ => slope P * (x-0)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have ht : ContDiff ℝ 1 (fun x : ℝ =>
      (series (vary P σ 0) q (1:Matter n r m) true 0 ↑(slope P * (x-0))).re) :=
    Complex.reCLM.contDiff.comp ((h.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff.comp he))
  simpa only [real_zero,Complex.ofReal_re] using ht

include h in
theorem differentiable_charge (hn : Large (expense P r m q) n r m) (hu : |s| ≤ 201/500) :
    ContDiffAt ℝ 1 (chargedPressure P σ n r m q) s := by
  have hh := valid_zero (Rain.shifted h hu) (hn.shift σ s)
  exact ((zero_differentiable P σ n r m q).contDiffAt.log hh.ne').div_const _

end Tide
end Track
end Plaquette
