module

public import Plaquette.FlowTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One real parameter controls every state of a finite trajectory, with exact terminal cancellation. -/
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

structure Start (q : ℝ → ℝ) (h r T U : ℝ) (J : ℕ → ℕ) (p : ℝ → State n) (l u : ℝ) : Prop where
  order : l ≤ u
  track : Tracks (Set.Icc l u) (J 0) p
  live : ∀ x ∈ Set.Icc l u, (p x).Live (q x) h (J 0) r U
  left : T ≤ (p l).t
  right : (p u).t ≤ -T

def Schedule (n : ℕ) (q : ℝ → ℝ) (h : ℝ) (J : ℕ → ℕ) (b r ρ l u : ℝ) (m : ℕ) :=
  ∀ x ∈ Set.Icc l u, ∀ i < m, Setup n (q x) h (J i) (J (i+1)) b r ρ

theorem Start.select (hz : Start q h r T U J p l₀ u₀) (g : Rule h b r ρ T U)
    (z : Schedule n q h J b r ρ l₀ u₀ m) :
    ∃ l u, Set.Icc l u ⊆ Set.Icc l₀ u₀ ∧ Window q h r T U J p l u m := by
  induction m with
  | zero => exact window_zero hz.order hz.track hz.live g.tpos hz.left hz.right
  | succ m ih =>
    obtain ⟨l,u,hs,w⟩ := ih (fun x hx i hi => z x hx i (by omega))
    obtain ⟨l',u',hs',w'⟩ := w.step g (fun x hx => z x (hs hx) m (by omega))
    exact ⟨l',u',hs'.trans hs,w'⟩

theorem Start.choose (hz : Start q h r T U J p l₀ u₀) (g : Rule h b r ρ T U)
    (z : Schedule n q h J b r ρ l₀ u₀ m) :
    ∃ x ∈ Set.Icc l₀ u₀, (run J p m x).t = 0 ∧ ∀ i ≤ m, InBand q h r T U J p i x := by
  obtain ⟨l,u,hs,w⟩ := hz.select g z
  have ht : (0:ℝ) ∈ Set.Icc ((run J p m u).t) ((run J p m l).t) := by
    rw [w.start,w.stop,Set.mem_Icc]
    exact ⟨neg_nonpos.mpr (width_pos g.tpos _).le,(width_pos g.tpos _).le⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' w.ordered w.regular.cont ht
  exact ⟨x,hs hx,h,w.survives x hx⟩

end Coarse
end Plaquette
