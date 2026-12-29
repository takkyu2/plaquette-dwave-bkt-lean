module

public import Plaquette.FlowWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At each step the interval itself is reduced only after the new amplitudes have been proved continuous. -/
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

theorem Window.step (w : Window q h r T U J p l₀ u₀ i₀) (g : Rule h b r ρ T U)
    (z : ∀ x ∈ Set.Icc l₀ u₀, Setup n (q x) h (J i₀) (J (i₀+1)) b r ρ) :
    ∃ l u, Set.Icc l u ⊆ Set.Icc l₀ u₀ ∧ Window q h r T U J p l u (i₀+1) := by
  have cur := fun x hx => w.survives x hx i₀ le_rfl
  have h₁ : Tracks (Set.Icc l₀ u₀) (J (i₀+1)) (run J p (i₀+1)) := by
    rw [run]
    exact w.regular.advance fun x hx =>
      (cur x hx).1.solvent (z x hx) (g.fits (z x hx) (cur x hx).2)
  have h₂ (x) (hx : x ∈ Set.Icc l₀ u₀) :
      |(run J p (i₀+1) x).t - (run J p i₀ x).t| ≤ width T i₀ / 2 := by
    rw [run]
    exact ((cur x hx).1.increase (z x hx)).trans (g.change _)
  have hl : width T (i₀+1) ≤ (run J p (i₀+1) l₀).t := by
    have hh := (abs_le.mp (h₂ l₀ (Set.left_mem_Icc.mpr w.ordered))).1
    rw [w.start] at hh
    rw [width_succ]; linarith
  have hu : (run J p (i₀+1) u₀).t ≤ -width T (i₀+1) := by
    have hh := (abs_le.mp (h₂ u₀ (Set.right_mem_Icc.mpr w.ordered))).2
    rw [w.stop] at hh
    rw [width_succ]; linarith
  obtain ⟨l,u,⟨hl',hs⟩,he,hf,hg⟩ := trim w.ordered h₁.cont (width_pos g.tpos _) hl hu
  refine ⟨l,u,hs,hl',h₁.mono hs,?_,he,hf⟩
  intro x hx a ha
  rcases Nat.lt_or_eq_of_le ha with hh|rfl
  · exact w.survives x (hs hx) a (Nat.le_of_lt_succ hh)
  refine ⟨?_,hg x hx⟩
  have hc := z x (hs hx)
  have hv := cur x (hs hx)
  rw [run]
  exact hv.1.advance hc (g.fits hc hv.2) (g.next hc hv.2)

end Coarse
end Plaquette
