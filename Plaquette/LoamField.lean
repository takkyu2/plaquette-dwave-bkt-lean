module

public import Plaquette.LoamBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The relative change of height is a translation, even if the individual heights are singular. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


variable {E : Background n}

def drift (D E : Background n) : Background n :=
  ⟨∅,1,D.field-E.field,D.offset-E.offset⟩

theorem lifted_add (h₁ : (drift D E).lifted s j X ψ) (h₂ : E.lifted s j X φ) :
    D.lifted s j X (ψ+φ) := by
  intro x hx
  obtain ⟨a,m,h₁⟩ := h₁ x hx
  obtain ⟨b,l,h₂⟩ := h₂ x hx
  refine ⟨fun i => ?_,m+l,?_⟩
  · simp only [rot_add,Pi.add_apply,a,b,drift,Pi.sub_apply]
    ring
  simp only [drift,Pi.sub_apply] at h₁
  rw [Pi.add_apply,Int.cast_add,← h₁,← h₂]
  ring

theorem lower (u : Test.Bound s h j X P M) (hh : δ ≤ h) : Test.Bound s δ j X P M := by
  refine ⟨u.nonneg,?_⟩
  intro T N H
  apply u.cost
  refine ⟨H.regular,H.nonneg,?_⟩
  intro z m I η p q a
  exact (H.le a).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (add_nonneg a.nonneg.1 a.nonneg.2)))
    (credit_pos ..).le) H.nonneg)

theorem moved (hψ : tiny j (ε*(h/4)/4) ψ) (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (u : Test.Bound s (h/2) j X P 1) (w : Test.Bound s (h/2) j X Q 1)
    (hc : P = shiftBy (ψ+origin n t) Q) :
    Link s (h/4) t ε j X P Q 1 := by
  refine ⟨lower u (by linarith),lower w (by linarith),?_⟩
  rw [hc,translated]
  exact hψ.diff he hu (by positivity)
    (lower (stationary w t) (by linarith))

structure Patch (s h t ε : ℝ) (j k : ℕ) (D E : Background n) (o : Site n) (d : ℕ) : Prop where
  same : ∀ X ⊆ square o d, D.remote j X ↔ E.remote j X
  relative : ∃ ψ, tiny k (ε*(h/4)/4) ψ ∧ (drift D E).lifted s j (square o d) (ψ+origin n t)

theorem within (h₁ : D.lifted s j Y ψ) (hu : X ⊆ Y) : D.lifted s j X ψ :=
  fun x hx => h₁ x (hx.mono le_rfl hu)

end Loam
end Coarse
end Plaquette
