module

public import Plaquette.FlowRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The actual finite-volume state path and its pointwise induction invariants. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {J : ℕ → ℕ} {p : ℝ → State n}

def run (J : ℕ → ℕ) (p : ℝ → State n) : ℕ → ℝ → State n
  | 0 => p
  | i+1 => fun x => (run J p i x).advance (J i) (J (i+1))

def InBand (q : ℝ → ℝ) (h r T U : ℝ) (J : ℕ → ℕ) (p : ℝ → State n) (i : ℕ) (x : ℝ) :=
  (run J p i x).Live (q x) h (J i) r (width U i) ∧ |(run J p i x).t| ≤ width T i

structure Window (q : ℝ → ℝ) (h r T U : ℝ) (J : ℕ → ℕ) (p : ℝ → State n)
    (l u : ℝ) (i : ℕ) : Prop where
  ordered : l ≤ u
  regular : Tracks (Set.Icc l u) (J i) (run J p i)
  survives : ∀ x ∈ Set.Icc l u, ∀ a ≤ i, InBand q h r T U J p a x
  start : (run J p i l).t = width T i
  stop : (run J p i u).t = -width T i

theorem window_zero (ho : l₀ ≤ u₀) (hp : Tracks (Set.Icc l₀ u₀) (J 0) p)
    (hs : ∀ x ∈ Set.Icc l₀ u₀, (p x).Live (q x) h (J 0) r U)
    (ht : 0 < T) (hl : T ≤ (p l₀).t) (hu : (p u₀).t ≤ -T) :
    ∃ l u, Set.Icc l u ⊆ Set.Icc l₀ u₀ ∧ Window q h r T U J p l u 0 := by
  obtain ⟨l,u,⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := trim ho hp.cont ht hl hu
  refine ⟨l,u,h₂,h₁,hp.mono h₂,?_,by simpa [width,run] using h₃,by simpa [width,run] using h₄⟩
  intro x hx i hi
  have : i=0 := by omega
  simpa only [this,InBand,run,width,pow_zero,mul_one] using And.intro (hs x (h₂ hx)) (h₅ x hx)

theorem Rule.change (hr : Rule h b r ρ T U) (i : ℕ) :
    axisCost h * width U i ≤ width T i / 2 := by
  rw [width,width,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr.drift (by positivity)).trans_eq (by ring)

end Coarse
end Plaquette
