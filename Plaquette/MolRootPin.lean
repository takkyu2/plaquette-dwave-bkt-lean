module

public import Plaquette.MolRootArg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convergence of projected finite-volume minimizers at fixed limiting filling. -/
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

variable {u V : ℝ → ℝ} {a : ℕ → ℝ} {j ψ : ℕ → ℕ}

def objective (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) (k : ℕ) (s : ℝ) :=
  protectedLog (vary P σ s) n r m c - density n r m k/2 * slope P * s

theorem obj_eq (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) (k : ℕ) (s : ℝ) :
    objective P σ n r m c k s = values P σ n r m c k s / (28*size n r m) := by
  have hp := size_pos n r m
  rw [objective,values,protectedLog,density]
  field_simp
  ring

variable (hv : Profile P σ r m c V)
  (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ))
  (hw : ∀ᶠ n in atTop, a n ∈ fieldBand)
  (hbest : ∀ᶠ n in atTop, IsMinOn (values P σ n r m c (j n)) fieldBand (a n))

include h hv hd hw in
theorem objective_limit (hx : s ∈ fieldBand) (hψ : StrictMono ψ)
    (hu : Tendsto (a ∘ ψ) atTop (𝓝 s)) :
    Tendsto (fun l => objective P σ (ψ l) r m c (j (ψ l)) (a (ψ l))) atTop
      (𝓝 (V s - ρ/2 * slope P * s)) := by
  have hl := moving h (hw.mono fun _ hi => in_range hi) hψ hu (hv _ hx)
  exact hl.sub ((((hd.comp hψ.tendsto_atTop).div_const 2).mul_const (slope P)).mul hu)

include h hv hd hw hbest in
theorem cluster_min (hx : s ∈ fieldBand) (hp : MapClusterPt s atTop a) :
    minimumAt V (slope P) ρ s := by
  obtain ⟨ψ,hψ,hu⟩ := hp.tendsto_subseq
  intro y hy
  refine le_of_tendsto_of_tendsto (objective_limit h hv hd hw hx hψ hu)
    (objective_limit (a:=fun _ => y) h hv hd (Eventually.of_forall fun _ => hy)
      hy hψ tendsto_const_nhds) ?_
  filter_upwards [hψ.tendsto_atTop.eventually hbest] with l hl
  have hh := size_pos (ψ l) r m
  rw [obj_eq,obj_eq]
  exact div_le_div_of_nonneg_right (hl hy) (by positivity)

include h hd hw hbest in
theorem unique_field :
    ∃ s ∈ fieldBand, Tendsto a atTop (𝓝 s) := by
  obtain ⟨V,hv⟩ := has_profile h
  have hc : IsCompact fieldBand := isCompact_Icc
  obtain ⟨x,hx,hp⟩ := hc.exists_mapClusterPt (tendsto_principal.mpr hw)
  refine ⟨x,hx,hc.tendsto_nhds_of_unique_mapClusterPt hw (fun y hy ht => ?_)⟩
  exact one_min h hv hy hx (cluster_min h hv hd hw hbest hy ht) (cluster_min h hv hd hw hbest hx hp)

end Tide
end Track
end Mol
end Plaquette
