module

public import Plaquette.ElbowRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recover the limit of a specified ordered pair from the pressure at zero winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable {O I E : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype E]
  {G : Cell O I E} {β α d₀ K : ℝ} {f g : Fin 4 → O}


open Flux
variable {U : ∀ n, Family n} {cell : ℕ → Cell O I E} {weight loss : ℕ → ℝ} {c : ℝ}

def Resolved (a b : ℝ) (l : Form) (U : ∀ n, Family n) (cell : ℕ → Cell O I E) (β : ℝ)
    (f g : Fin 4 → O) (weight loss : ℕ → ℝ) (K : ℝ) :=
  ∀ᶠ n in atTop, Ready a b (U n) ∧ (∀ X, Summable (U n X univ)) ∧
    bare (cell n) β = K ∧ (∃ d₀, Correct l (U n) (cell n) β f g d₀) ∧
    ∃ z, Readout l (U n) (closedRatio (cell n) none β n) (observe l (cell n) β f g)
      (weight n) z (loss n)

theorem Resolved.follows (h : Resolved a b l U cell β f g weight loss K)
    (ha : Big a) (hb : 2*a ≤ b) (hβ : 0 ≤ β)
    (he : Tendsto loss atTop (𝓝 0))
    (ht : Tendsto (fun n => weight n*signal a l (U n)) atTop (𝓝 c)) (p : ∀ n, Mark n) :
    Tendsto (fun n => value l (cell n) β f g (p n)) atTop (𝓝 (c/16)) := by
  refine limit (W:=fun n => closedRatio (cell n) none β n)
    (V:=fun n => observe l (cell n) β f g) ?_ ha hb he ht (K:=bill K) ?_
  · filter_upwards [h] with n hn using ⟨hn.1,hn.2.1,hn.2.2.2.2⟩
  filter_upwards [h,eventually_ge_atTop (2*l.length)] with n hn hy
  obtain ⟨hf,_,hk,⟨d₀,hd⟩,_⟩ := hn
  rw [← hk]
  exact ⟨_,hd.measured hf.sym hβ (by unfold side;omega) (p n)⟩


end Elbow
end Plaquette
