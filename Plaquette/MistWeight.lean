module

public import Plaquette.MistPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compatibility of a complex continuation with the current permutations and comparisons. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

open Pool Circuit
variable {C : Circuit n α} {π₀ : Picture n} {p q : ℝ → α → ℝ} {b₀ : α → ℝ}
  {σ : Equiv.Perm α} {i l : ℕ} {D : Coarse.Background n}

structure Path (C : Circuit n α) (r a : ℝ) (p : ℝ → α → ℝ) (F : ℂ → α → ℂ) : Prop where
  pos : 0 < r
  smooth : Smooth r C.list F
  line : ∀ q : ℝ, |q| < r → F q = fun i => (p q i:ℂ)
  cost : ∀ z ∈ disk r, C.Budget a fun i => ‖F z i‖

def Acts (C : Circuit n α) (p : ℝ → α → ℝ) (r : ℝ) (π₀ : Picture n) :=
  ∃ σ, ∀ t, |t| < r → C.Reindexes (p t) π₀ σ

def Even (C : Circuit n α) (p : ℝ → α → ℝ) (r : ℝ) :=
  (∀ o, Acts C p r (frameOnly (Coarse.relocate o))) ∧
   Acts C p r (frameOnly (exchange n)) ∧ Acts C p r (frameOnly (reverseX n)) ∧
   Acts C p r (reverseAll n)

theorem Even.real (h : Even C p r) (hr : 0 < r) : C.Ensemble (p 0) := by
  have hf (π₀ : Picture n) (hp : Acts C p r π₀) : C.Action (p 0) π₀ :=
    ⟨_,hp.choose_spec 0 (by simpa)⟩
  exact ⟨fun o => hf _ (h.1 o),hf _ h.2.1,hf _ h.2.2.1,hf _ h.2.2.2⟩

variable (h : Path C r a p F)
include h
theorem Path.zero : F 0 = fun i => (p 0 i:ℂ) := by
  simpa using h.line 0 (by simpa using h.pos)

theorem Path.real : C.Budget a (p 0) := by
  have hh := h.cost 0 (Metric.mem_ball_self h.pos)
  rw [h.zero] at hh
  unfold Circuit.Budget Circuit.tax at hh ⊢
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_abs] using hh

theorem Path.act (he : Acts C p r π₀) (ht : ∀ z, π₀.value z = z)
    (hz : z ∈ disk r) (s t : ℝ) : (tint C (F z)).HasAction π₀ s t := by
  obtain ⟨σ,hh⟩ := he
  have hu := hh 0 (by simpa using h.pos)
  refine tint_action hu ht ?_ s t
  intro i hi
  have hv : σ i ∈ C.list := by rw [← hu.allowed];exact (pass_mem ..).mpr hi
  let g := fun y : ℝ => (p y i:ℂ)
  have h₁ : Air.Ext r g (fun z => F z (σ i)) := by
    refine ⟨h.smooth _ hv,fun y hy => ?_⟩
    dsimp only [g];rw [h.line _ hy];dsimp only;rw [(hh y hy).coeff _ hi]
  have h₂ : Air.Ext r g (fun z => F z i) := by
    refine ⟨h.smooth _ hi,fun y hy => ?_⟩
    dsimp only [g];rw [h.line _ hy]
  exact h₁.unique h₂ h.pos hz


end Mist
end Plaquette
