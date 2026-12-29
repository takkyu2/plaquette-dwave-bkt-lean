module

public import Plaquette.Compass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Symmetry of bond moments and realization of all ten spins in the electronic space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

variable {V D : Type} [Fintype V] [Fintype D] [Nonempty D]

open Crown
def flatMap (M : V → Tile κ) (s : V × Bool) := M s.1 s.2
def sample (G : Compass V D) (M : V → Tile κ) (a : D) (x : V) (p : Pin) :=
  M (survey G.T G.r a x p.1) p.2

variable {M : V → Tile κ} (h : Distinct (flatMap M)) (μ : Sq κ →ₗ[ℝ] ℝ)
include h

omit [Fintype V] in
theorem separated {x y : V} (e : x ≠ y) (i j : Bool) (A B : Sq Bool) :
    Commute ((M x i).op A) ((M y j).op B) :=
  h (show (x,i) ≠ (y,j) from fun b => e (congrArg Prod.fst b)) A B

omit [Fintype V] in
theorem mirrored {f : Spot κ → Spot κ → ℝ}
    (hs : ∀ {R S : Spot κ}, (∀ A B, Commute (R.op A) (S.op B)) → f R S = f S R)
    (t : Bool) (x y : V) : joint f (M x) (M y) t = joint f (M y) (M x) t := by
  by_cases e : x = y
  · rw [e]
  have k (i j : Bool) : f (M x i) (M y j) = f (M y j) (M x i) :=
    hs (separated h e i j)
  unfold joint
  rw [k,k,k,k,add_comm (f (M y true) (M x false))]

omit [Fintype V] in
theorem mirrored_b (t : Bool) (x y : V) :
    bVal μ (M x) (M y) t = bVal μ (M y) (M x) t := by
  unfold bVal
  rw [mirrored h]
  intro R S d
  rw [xy,xy,lateral,lateral,(d up down).eq,(d down up).eq,add_comm]

omit [Fintype V] in
theorem mirrored_q (t : Bool) (x y : V) :
    qVal μ (M x) (M y) t = qVal μ (M y) (M x) t := by
  unfold qVal
  rw [mirrored h]
  intro R S d
  rw [zz,zz,long,long,(d axial axial).eq]

omit [Fintype V] [Fintype D] [Nonempty D] in
theorem separated_sample (G : Compass V D) (a : D) (x : V) : Distinct (sample G M a x) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  exact h (i := (survey G.T G.r a x i,u)) (j := (survey G.T G.r a x j,v))
    (by
      rw [ne_eq,Prod.mk.injEq]
      exact fun b => e (Prod.ext (G.distinct a x b.1) b.2))

end Stellar
end Plaquette
