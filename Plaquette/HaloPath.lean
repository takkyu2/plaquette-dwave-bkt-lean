module

public import Plaquette.LumenSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recover an ordered double limit from arbitrary slowly growing test distances. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Halo
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Lumen
variable {U W : ℕ → SpinWave.Point} {φ ψ : ℕ → ℕ} {κ θ : ℕ → ℝ} {a s : ℝ}

def slot (ψ : ℕ → ℕ) (n : ℕ) := Nat.findGreatest (fun i => ψ i ≤ n) n

theorem slot_le (h : ψ 0 ≤ n) : ψ (slot ψ n) ≤ n :=
  Nat.findGreatest_spec (P:=fun i => ψ i ≤ n) (Nat.zero_le n) h

theorem slot_grows (ψ : ℕ → ℕ) : Tendsto (slot ψ) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (ψ i),eventually_ge_atTop i] with n hn hi
  exact Nat.le_findGreatest hi hn

theorem slot_at (h : StrictMono ψ) (i : ℕ) : slot ψ (ψ i) = i :=
  le_antisymm (h.le_iff_le.mp (slot_le (h.monotone (Nat.zero_le _))))
    (Nat.le_findGreatest (h.id_le _) le_rfl)

theorem pick {B : ℕ → ℕ → Prop} (h : ∀ i, ∃ᶠ n in atTop, B i n) :
    ∃ ψ, StrictMono ψ ∧ ∀ i, B i (ψ i) := by
  choose f h₁ h₂ using fun i k => frequently_atTop.mp (h i) (k+1)
  let ψ (i : ℕ) : ℕ := Nat.rec (f 0 0) (fun j t => f (j+1) t) i
  refine ⟨ψ,strictMono_nat_of_lt_succ (fun i => h₁ (i+1) (ψ i)),?_⟩
  rintro (_|i)
  · exact h₂ 0 0
  exact h₂ (i+1) (ψ i)

theorem grid_path {f : ℕ × ℕ → ℝ} {P : ℕ → ℕ → Prop}
    (hp : ∀ i, ∀ᶠ n in atTop, P i n)
    (ht : ∀ d : ℕ → ℕ, Tendsto d atTop atTop → (∀ᶠ n in atTop, P (d n) n) →
      Tendsto (fun n => f (d n,n)) atTop (𝓝 a)) :
    Tendsto f grid (𝓝 a) := by
  intro S hS
  by_contra hh
  have hb : ∃ᶠ k in grid, f k ∉ S := by
    intro h'
    exact hh (h'.mono fun _ he => not_not.mp he)
  obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop ((frequently_curry_iff _).mp hb)
  choose N hN using fun i => eventually_atTop.mp (hp (φ i))
  obtain ⟨ψ,hψ,hb⟩ := pick (B:=fun i n => f (φ i,n) ∉ S ∧ N i ≤ n)
    (fun i => (he i).and_eventually (eventually_ge_atTop _))
  have hu : ∀ᶠ n in atTop, P (φ (slot ψ n)) n := by
    filter_upwards [eventually_ge_atTop (ψ 0)] with n hn
    exact hN _ n ((hb _).2.trans (slot_le hn))
  have hv := (ht _ (hφ.tendsto_atTop.comp (slot_grows ψ)) hu).comp hψ.tendsto_atTop
  obtain ⟨i,hi⟩ := (hv.eventually hS).exists
  simp only [Function.comp_apply,slot_at hψ] at hi
  exact (hb i).1 hi

end Halo
end Plaquette
