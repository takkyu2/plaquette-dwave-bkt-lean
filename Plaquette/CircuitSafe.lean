module

public import Plaquette.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pass from a local bound on the real entries and permutations of those entries to the initial test estimates. -/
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

theorem Localized.safe (h : C.Localized) (ha : Big a) (hx : z ∈ Theta.interval a)
    (hf : C.Budget a f) : (C.pool f).Safe a (Theta.root a z) z spare := by
  refine ⟨⟨h.labels,fun i hi => ⟨h.wire _ hi,fun x hx => ?_⟩,h.close⟩,
    fun _ _ _ _ _ he => False.elim (he rfl),fun _ _ => by exact Nat.le_succ _,
    hf.base,fun i _ => positive ha _ _ _ i,fun o => ?_⟩
  · simp [pool,Jacobi.z] at hx
  exact (sum_le_sum fun i _ => C.rated_le ha hx f i).trans (hf.bound o)

structure Reindexes (C : Circuit n α) (f : α → ℝ) (p : Picture n) (σ : Equiv.Perm α) : Prop where
  allowed : σ.finsetCongr C.list = C.list
  gate : Preserves σ C.gate
  site : ∀ i, C.site (σ i) = p.label (C.site i)
  coeff : ∀ i ∈ C.list, f (σ i) = f i
  wire : ∀ i ∈ C.list, C.wire (σ i) = turn p (C.wire i)

def Action (C : Circuit n α) (f : α → ℝ) (p : Picture n) := ∃ σ, C.Reindexes f p σ

theorem Action.moves (g : C.Action f π₀) (s z : ℝ) : (C.pool f).HasAction π₀ s z := by
  obtain ⟨σ,h⟩ := g
  refine ⟨σ,h.allowed,h.site,h.gate,fun _ _ => rfl,?_,?_,h.wire⟩
  · intro i hi
    exact (congrArg Complex.ofReal (h.coeff _ hi)).trans (π₀.real _).symm
  intro i hi
  exact (congrArg (fun I => key s (I,0)) (h.wire _ hi)).trans (turn_stamp π₀ _ _)

def Ensemble (C : Circuit n α) (f : α → ℝ) :=
  (∀ o, C.Action f (frameOnly (Coarse.relocate o))) ∧
    C.Action f (frameOnly (exchange n)) ∧ C.Action f (frameOnly (reverseX n)) ∧
    C.Action f (reverseAll n)

theorem turn_identity (I : Flow n) : turn (conjugate n) I = I := by
  funext b x
  have hh : onBond (conjugate n) (x,b) = (x,b) := rfl
  have he := turn_on (conjugate n) I (x,b)
  rw [hh] at he
  cases b <;> exact he

theorem Ensemble.moves (h : C.Ensemble f) (s z : ℝ) : (C.pool f).Symmetric s z := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  refine ⟨fun o => (h₀ o).moves s z,h₁.moves s z,h₂.moves s z,h₃.moves s z,
    Action.moves ?_ _ _⟩
  refine ⟨Equiv.refl _,?_,fun _ _ => Iff.rfl,?_,fun _ _ => rfl,fun _ _ => (turn_identity _).symm⟩
  · ext; simp
  intro i
  change C.site i = (C.site i).map (Equiv.refl _).toEmbedding
  simp

end Circuit

end Seed
end Plaquette
