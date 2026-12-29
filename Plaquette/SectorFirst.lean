module

public import Plaquette.ModeUndo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common sector comparison for all charges. The factor of the bare Coulomb field is explicit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

def Testable (C : Circuit n α) (a ε : ℝ) (j : ℕ) (f : α → ℝ) (z : ℝ)
    (X : (α → ℝ) → Site n → Site n → Winding → ℂ) :=
  ∀ (x y : Site n) (v : Winding) (g : α → ℝ), shortBand n j v →
    (x=y ∨ 13440000 ≤ R (x-y)) → C.Budget a g → C.Agrees (wireData x y v) f g →
    let Y := pay a z x y v * X f 0 0 0
    Gap (X g x y v) Y (1/10) ∧ (x=y → Gap (X g x y v) Y (5*ε))

theorem Localized.stack [DecidableEq α] {d m₀ : ℕ} (h : C.Localized) (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m₀ w (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i : ℕ) :
    ∃ z ∈ Theta.interval a, C.Testable a ε (levels d m₀) f z (C.stack a i z) := by
  obtain ⟨z,hz,hs⟩ := h.first ha hb he hf hp i
  obtain ⟨c,hc,ht⟩ := undo (α:=α) (i:=i) n ha.big hz
  refine ⟨z,hz,fun x y v g hw hxy hg hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs x y v g hw hxy hg hd
  dsimp only
  rw [ht,ht,pay_zero,mul_one,(nothing (0:Site n)).1,(nothing (0:Site n)).2,← mul_assoc _ c,
    mul_comm _ c]
  exact ⟨h₁.scale _,fun h => (h₂ h).scale _⟩

theorem Draw.test (hu : Draw a z u) (ha : Big a)
    {F : ℕ → (α → ℝ) → Site n → Site n → Winding → ℂ}
    {G : (α → ℝ) → Site n → Site n → Winding → ℂ}
    (h : ∀ i, C.Testable a ε j f (u i) (F i))
    (ht : ∀ g x y w, Tendsto (fun i => F i g x y w) atTop (𝓝 (G g x y w))) :
    C.Testable a ε j f z G := by
  intro x y v g hw hxy hg hd
  have hp := (hu.pay ha x y v).mul (ht f 0 0 0)
  have hq (k : ℕ) := h k x y v g hw hxy hg hd
  exact ⟨Gap.pass (ht g x y v) hp (fun k => (hq k).1),
    fun hy => Gap.pass (ht g x y v) hp (fun k => (hq k).2 hy)⟩

end Circuit

end Seed
end Plaquette
