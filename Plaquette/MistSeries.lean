module

public import Plaquette.AirUnique
public import Plaquette.SeedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Fixed-letter packet families and finite real-charge series on a complex disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

def Smooth (r : ℝ) (E : Finset α) (F : ℂ → α → ℂ) :=
  ∀ i ∈ E, DifferentiableOn ℂ (fun z => F z i) (disk r)

theorem Smooth.mono (h : Smooth r E F) (ht : t ≤ r) : Smooth t E F :=
  fun i hi => (h i hi).mono (Metric.ball_subset_ball ht)

theorem Smooth.term (h : Smooth r E F) (H : Contact α) (ha : A ⊆ E) :
    DifferentiableOn ℂ (fun z => Polymer.term H (F z) A) (disk r) := by
  by_cases he : Fits H A
  · simp only [Polymer.term,he,ite_true]
    exact jet_prod fun i hi => h i (ha hi)
  simp only [Polymer.term,he,ite_false]
  exact differentiableOn_const _

theorem Smooth.series (h : Smooth r E F) (s : ℝ) (I : Flow n) (φ : Face n)
    (H : Contact α) (W : α → Word n) :
    DifferentiableOn ℂ (fun z => Seed.series s I φ H E W (F z)) (disk r) :=
  jet_sum fun _ hA => (h.term H (mem_powerset.mp hA)).mul (differentiableOn_const _)

theorem Smooth.route (h : Smooth r E F) (s : ℝ)
    (H : Contact α) (X : α → Label n) (W : α → Word n) :
    Sky.Route (disk r) 0 (fun z => feed s 0 0 H X E W (F z)) := by
  intro Y _
  unfold feed press
  apply Jet.sum
  intro A ha
  have hu := (mem_zones.mp (mem_filter.mp ha).1).1
  exact (Jet.constant _ _).scale (h.term H hu)

end Mist
end Plaquette
