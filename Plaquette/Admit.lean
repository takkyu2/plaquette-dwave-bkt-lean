module

public import Plaquette.GateChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single linear estimate for all edge choices at once. No norm or sign assumption on an individual terminal trace is implicit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology NormedSpace
variable {M : Type} [NormedRing M] [NormedAlgebra ℂ M]
  {r s t c d b a : ℝ} {X Y : M}

def Spent (P : M → ℝ → Prop) (X : M) (a : ℝ) :=
  0 ≤ a ∧ ∀ f : M →ₗ[ℂ] ℂ, ∀ d : ℝ, 0 ≤ d →
    (∀ Y b, P Y b → ‖f Y‖ ≤ b*d) → ‖f X‖ ≤ a*d

variable {P : M → ℝ → Prop}

theorem given (ha : 0 ≤ a) (h : P X a) : Spent P X a :=
  ⟨ha,fun _ _ _ hf => hf X a h⟩

theorem Spent.increase (h : Spent P X a) (he : a ≤ b) : Spent P X b :=
  ⟨h.1.trans he,fun f d hd hf => (h.2 f d hd hf).trans (mul_le_mul_of_nonneg_right he hd)⟩

theorem Spent.plus (h : Spent P X a) (g : Spent P Y b) : Spent P (X+Y) (a+b) := by
  refine ⟨add_nonneg h.1 g.1,fun f d hd hf => ?_⟩
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 f d hd hf) (g.2 f d hd hf))

theorem Spent.scale (h : Spent P X a) (z : ℂ) : Spent P (z • X) (‖z‖ * a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun f d hd hf => ?_⟩
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 f d hd hf) (norm_nonneg _)

theorem Spent.many {J : Type} {S : Finset J} {T : J → M} {w : J → ℝ}
    (h : ∀ i ∈ S, Spent P (T i) (w i)) : Spent P (∑ i ∈ S, T i) (∑ i ∈ S, w i) := by
  refine ⟨sum_nonneg (fun _ hi => (h _ hi).1),fun f d hd hf => ?_⟩
  rw [map_sum,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum fun _ hi => (h _ hi).2 f d hd hf)

theorem Spent.go {Q : M → ℝ → Prop} (h : Spent P X a) (hn : 0 ≤ c)
    (step : ∀ T b, P T b → Spent Q (Y*T) (c*b)) :
    Spent Q (Y*X) (c*a) := by
  refine ⟨mul_nonneg hn h.1,fun f d hd hf => ?_⟩
  rw [mul_comm c a,mul_assoc]
  apply h.2 (f.comp (LinearMap.mulLeft ℂ Y)) _ (mul_nonneg hn hd)
  intro T b hT
  rw [← mul_assoc,mul_comm b]
  exact (step T b hT).2 f _ hd hf

theorem Spent.many' {J : Type} {S : Finset J} {T : J → M} {w : J → ℝ}
    (h : ∀ i ∈ S, Spent P (T i) (w i)) (h' : (∑ i ∈ S, w i) ≤ a) :
    Spent P (∑ i ∈ S, T i) a := (Spent.many h).increase h'

end Beads
end Plaquette
