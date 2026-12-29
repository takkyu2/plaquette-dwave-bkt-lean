module

public import Plaquette.VaporMat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sums, ordered products, powers and restrictions, with no constants depending on the ambient box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Coarse.Sky
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

variable {α : Type}
theorem Mat.sum {D : Finset α} {F : α → ℝ → CM κ}
    (hf : ∀ i ∈ D, Mat r x (F i)) :
    Mat r (D.card*x) (fun t => ∑ i ∈ D, F i t) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using Mat.const (r:=r) (le_refl ‖(0:CM κ)‖)
  | @insert i D hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (hf i (mem_insert_self ..)).add (ih (fun _ hx => hf _ (mem_insert_of_mem hx)))

theorem Mat.list [Nonempty κ] {F : α → ℝ → CM κ} (D : List α)
    (hf : ∀ i ∈ D, Mat r x (F i)) :
    Mat r (x^D.length) (fun t => (D.map (fun i => F i t)).prod) := by
  induction D with
  | nil => simpa using Mat.const (r:=r) (norm_one (α:=CM κ)).le
  | cons i D ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (hf i (by simp)).mul (ih (fun _ hx => hf _ (List.mem_cons_of_mem _ hx)))

theorem Mat.ordered [Nonempty κ] {D : Finset α} {F : α → ℝ → CM κ}
    (hf : ∀ i ∈ D, Mat r x (F i)) :
    Mat r (x^D.card) (fun t => pack D (fun i => F i t)) := by
  simpa only [pack,length_toList] using Mat.list (F:=F) D.toList
    (fun i hi => hf _ (mem_toList.mp hi))

theorem pow (hp : Air.Box r x p) (k : ℕ) :
    Air.Box r (x^k) (fun t => p t ^ k) := by
  induction k with
  | zero => simpa using Air.Box.const (R:=r) 1
  | succ k ih => simpa only [pow_succ] using ih.mul hp

theorem bigger {u : ℝ → ℝ} (hp : Air.Holds a r x u) (he : x ≤ y) :
    Air.Holds a r y u := Air.Box.mono hp le_rfl he

theorem scalar {u : ℝ → ℝ} (hp : Air.Holds a r x u) (k : ℕ) :
    Air.Holds a r (x^k) (fun t => u t ^ k) := by
  unfold Air.Holds
  simpa only [Complex.ofReal_pow] using Vapor.pow hp k

end Vapor

end Cellar.Wire
end Plaquette
