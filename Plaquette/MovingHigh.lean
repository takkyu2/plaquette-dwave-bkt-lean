module

public import Plaquette.MovingGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full grouped output admits a representation by moving frequencies. -/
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

variable {S T : Set ℝ} {P₀ Q₀ : ℝ → Packet n} {c : ℝ → ℂ}
    {p : ℝ → Batch n} {r : ℝ → ℝ}

variable {α : Type} {G : Contact α} {A B D : Finset α} {u : ℝ → α → Packet n}
    {w : ℝ → α → ℂ} {f : ℝ → Finset α → Packet n}


variable [DecidableEq α]

theorem moves_renew (G : Contact α) (hu : ∀ i ∈ D, Moves S (fun x => u x i))
    (hf : ∀ E ⊆ D, Moves S (fun x => f x E)) (ha : A ⊆ D) :
    Moves S (fun x => Polymer.renew G (f x) (u x) A) :=
  (Moves.prod (u:=u) (A:=solo G A) (fun _ hi => hu _ (ha (solo_sub _ _ hi)))).mult
    (hf _ ((rest_sub G A).trans ha))

theorem moves_higher (hu : ∀ i ∈ D, ContinuousOn (fun x => w x i) S)
    (hn : ∀ x ∈ S, ∀ E ⊆ D, gas G (w x) E ≠ 0)
    (hf : ∀ E ⊆ D, Moves S (fun x => f x E)) (ha : A ⊆ D) :
    Moves S (fun x => higher G D (w x) (f x) A) := by
  unfold higher fuse
  apply Moves.sum
  intro U hu'
  apply Moves.sum
  intro V hv
  by_cases he : U∪V = A
  · by_cases hh : 2 ≤ U.card + V.card
    · simp only [he,hh,ite_true]
      exact (hf _ ((mem_powerset.mp hu').trans ha)).scale
        (continuous_piece hu hn (fringe G D U) ((mem_powerset.mp hv).trans ha))
    simp only [he,hh,ite_true,ite_false]
    exact Moves.constant _ _
  simp only [he,ite_false]
  exact Moves.constant _ _

omit [DecidableEq α] in
theorem moves_pack {β : Type} [DecidableEq β] (G : Contact α) (L : Finset α → β)
    (hf : ∀ E ⊆ D, Moves S (fun x => f x E)) (Y : β) :
    Moves S (fun x => packUp G D L (f x) Y) :=
  Moves.sum fun _ he => hf _ (mem_zones.mp (mem_filter.mp he).1).1

end Coarse
end Plaquette
