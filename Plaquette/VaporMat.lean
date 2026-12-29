module

public import Plaquette.AirGermOp
public import Plaquette.FogLine
public import Plaquette.RigRaw
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Operations on matrix-valued holomorphic extensions with explicit costs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Coarse.Sky
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

def Mat (r K : ℝ) (f : ℝ → CM κ) :=
  ∃ F : ℂ → CM κ, DifferentiableOn ℂ F (disk r) ∧
    (∀ t : ℝ, |t| < r → F t = f t) ∧ ∀ z ∈ disk r, ‖F z‖ ≤ K

theorem Mat.const {X : CM κ} (h : ‖X‖ ≤ K) : Mat r K (fun _ => X) :=
  ⟨fun _ => X,differentiableOn_const _,fun _ _ => rfl,fun _ _ => h⟩

theorem Mat.congr (hf : Mat r K f) (he : ∀ t, f t = g₀ t) : Mat r K g₀ := funext he ▸ hf

theorem Mat.mono (hf : Mat r K f) (hm : K ≤ x) : Mat r x f := by
  obtain ⟨F,hd,ht,hb⟩ := hf
  exact ⟨F,hd,ht,fun _ hz => (hb _ hz).trans hm⟩

theorem Mat.add (hf : Mat r x f) (hg : Mat r y g₀) :
    Mat r (x+y) (fun t => f t + g₀ t) := by
  obtain ⟨F,hf,he,hb⟩ := hf
  obtain ⟨G,hg,hu,ha⟩ := hg
  exact ⟨fun z => F z + G z,hf.add hg,fun t ht => by
    dsimp only;rw [he _ ht,hu _ ht],fun z hz => cx_add (hb z hz) (ha z hz)⟩

theorem Mat.mul (hf : Mat r x f) (hg : Mat r y g₀) :
    Mat r (x*y) (fun t => f t * g₀ t) := by
  obtain ⟨F,hf,he,hb⟩ := hf
  obtain ⟨G,hg,hu,ha⟩ := hg
  exact ⟨fun z => F z * G z,hf.mul hg,fun t ht => by
    dsimp only;rw [he _ ht,hu _ ht],fun z hz => cx_mul (hb z hz) (ha z hz)⟩

theorem Mat.smul (hp : Air.Box r x p) (hg : Mat r y g₀) :
    Mat r (x*y) (fun t => p t • g₀ t) := by
  obtain ⟨F,hf,hb⟩ := hp
  obtain ⟨G,hg,hu,ha⟩ := hg
  refine ⟨fun z => F z • G z,hf.1.smul hg,fun t ht => by
    dsimp only;rw [hf.2 _ ht,hu _ ht],fun z hz => ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hb _ hz) (ha _ hz) (norm_nonneg _) ((norm_nonneg _).trans (hb _ hz))

theorem Mat.heat [Nonempty κ] (hf : Mat r x f) :
    Mat r (Real.exp x) (fun t => exp (f t)) := by
  obtain ⟨F,hd,he,hb⟩ := hf
  have hx : Differentiable ℂ (exp : CM κ → CM κ) := fun z =>
    (exp_analytic (𝕂 := ℂ) z).differentiableAt
  exact ⟨fun z => exp (F z),hx.comp_differentiableOn hd,fun t ht => congrArg _ (he t ht),
    fun z hz => (exp_price _).trans (Real.exp_le_exp.mpr (hb z hz))⟩

theorem Mat.read [Nonempty κ] (hf : Mat r x f) :
    Air.Box r (Fintype.card κ*x) (fun t => (f t).trace) := by
  obtain ⟨F,hd,he,hb⟩ := hf
  exact ⟨fun z => (F z).trace,
    ⟨(traceLinearMap κ ℂ ℂ).toContinuousLinearMap.differentiable.comp_differentiableOn hd,
      fun t ht => congrArg _ (he t ht)⟩,
    fun z hz => (complex_trace _).trans (mul_le_mul_of_nonneg_left (hb z hz) (by positivity))⟩

end Vapor

end Cellar.Wire
end Plaquette
