module

public import Plaquette.ModeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A closed set for the comparison. No assumption is imposed on the denominator after the cutoff is removed. -/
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

def Gap (X Y : ℂ) (ε : ℝ) := ‖X-Y‖ ≤ ε * ‖Y‖

namespace Gap
variable {X Y t : ℂ}

theorem divide (hy : Y ≠ 0) : Gap X Y ε ↔ ‖X/Y-1‖ ≤ ε := by
  rw [div_sub_one hy,norm_div,div_le_iff₀ (norm_pos_iff.mpr hy)]
  rfl

theorem cancel (ht : t ≠ 0) : Gap (t*X) (t*Y) ε ↔ Gap X Y ε := by
  rw [Gap,← mul_sub,norm_mul,norm_mul,mul_left_comm ε, mul_le_mul_iff_right₀ (norm_pos_iff.mpr ht)]
  rfl

theorem scale (h : Gap X Y ε) (t : ℂ) : Gap (t*X) (t*Y) ε := by
  rw [Gap,← mul_sub,norm_mul,norm_mul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem pass {v w : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 X)) (hw : Tendsto w atTop (𝓝 Y))
    (h : ∀ j, Gap (v j) (w j) ε) : Gap X Y ε :=
  le_of_tendsto_of_tendsto' (hv.sub hw).norm (hw.norm.const_mul ε) h
end Gap

def Compares (C : Circuit n α) (a ε : ℝ) (j : ℕ) (f : α → ℝ)
    (X : (α → ℝ) → Site n → Site n → Winding → ℂ) (Y : ℂ) :=
  ∀ (x y : Site n) (v : Winding) (g : α → ℝ), shortBand n j v →
    (x=y ∨ 13440000 ≤ R (x-y)) → C.Budget a g → C.Agrees (wireData x y v) f g →
    Gap (X g x y v) Y (1/10) ∧ (x=y → Gap (X g x y v) Y (5*ε))

theorem Localized.first [DecidableEq α] {d m₀ : ℕ} (h : C.Localized) (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m₀ w (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i : ℕ) :
    ∃ z ∈ Theta.interval a, C.Compares a ε (levels d m₀) f
      (fun g x y v => C.infinite a i g z (Height.field x y v) (offset x y v))
      (C.infinite a i f z 0 0) := by
  obtain ⟨z,u,e,hz,ht,hk⟩ := pick (h.compare ha hb he hf hp i)
  refine ⟨z,hz.target,fun x y v g hw hxy hg hs => ?_⟩
  have hu := hz.first ha.big ht C g i (Height.field x y v) (offset x y v)
  have hv := hz.first ha.big ht C f i 0 0
  have hq (k : ℕ) := (hk k).2 x y v g hw hxy hg hs
  exact ⟨Gap.pass hu hv (fun k => (Gap.divide (hk k).1).mpr (hq k).1),
    fun hy => Gap.pass hu hv (fun k => (Gap.divide (hk k).1).mpr ((hq k).2 hy))⟩

end Circuit

end Seed
end Plaquette
