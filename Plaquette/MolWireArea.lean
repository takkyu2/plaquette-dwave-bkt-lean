module

public import Plaquette.MolWireKeep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite Cartesian set of plates. Locality includes graded commutation with the entire algebra away from the support. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

abbrev Slot (V J : Type) := V × Tag J
def single (M : V → Tag J → Rep κ) (i : Slot V J) := M i.1 i.2

structure Family (M : V → Tag J → Rep κ) : Prop where
  apart : ∀ ⦃i j : Slot V J⦄, i ≠ j → Apart (single M i) (single M j)
  side : ∀ v i, (M v i).side = i.1

instance {M : V → Tag J → Rep κ} :
    CoeFun (Family M) (fun _ => ∀ ⦃i j : Slot V J⦄, i ≠ j → Apart (single M i) (single M j)) :=
  ⟨Family.apart⟩

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem Family.back (h : Family M) (v : V) : Back (M v) :=
  ⟨fun _ _ he => h (i:=(v,_)) (j:=(v,_)) (fun e => he (congrArg Prod.snd e)),h.side v⟩

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem Family.cross (h : Family M) (hv : v ≠ u) (i j : Tag J) :
    Apart (M v i) (M u j) :=
  h (i:=(v,i)) (j:=(u,j)) (fun e => hv (congrArg Prod.fst e))

def Away (M : V → Tag J → Rep κ) (s : Finset V) (C : CM κ) :=
  ∀ v ∉ s, ∀ i, Keeps (M v i) C

def Made (M : V → Tag J → Rep κ) (s : Finset V) (C : CM κ) :=
  ∀ Y : CM κ, (∀ v ∈ s, ∀ i, Keeps (M v i) Y) → Commute C Y

structure Here (M : V → Tag J → Rep κ) (s : Finset V) (C : CM κ) : Prop where
  away : Away M s C
  made : Made M s C

omit [DecidableEq V] [Fintype J] [DecidableEq J]

theorem Here.pass (h : Here M s C) (hy : Away M t Z) (hst : Disjoint s t) :
    Commute C Z := h.made Z fun _ hv => hy _ (disjoint_left.mp hst hv)

theorem Here.more (h : Here M s C) (hst : s ⊆ t) : Here M t C where
  away v hv := h.away v fun he => hv (hst he)
  made Y hy := h.made Y fun v hv => hy v (hst hv)

theorem Here.same (M : V → Tag J → Rep κ) (s : Finset V) : Here M s 1 :=
  ⟨fun _ _ _ _ => Commute.one_right _,fun _ _ => Commute.one_left _⟩

theorem Here.zero (M : V → Tag J → Rep κ) (s : Finset V) : Here M s 0 :=
  ⟨fun _ _ _ _ => Commute.zero_right _,fun _ _ => Commute.zero_left _⟩

theorem Here.scale {R : Type} [SMul R (CM κ)] [IsScalarTower R (CM κ) (CM κ)]
    [SMulCommClass R (CM κ) (CM κ)]
    (h : Here M s C) (a : R) : Here M s (a • C) :=
  ⟨fun v hv i A => (h.away v hv i A).smul_right _,fun Y hy => (h.made Y hy).smul_left _⟩

theorem Here.add (h : Here M s C) (k : Here M s Z) : Here M s (C+Z) :=
  ⟨fun v hv i A => (h.away v hv i A).add_right (k.away v hv i A),
    fun Y hy => (h.made Y hy).add_left (k.made Y hy)⟩

theorem Here.sub (h : Here M s C) (k : Here M s Z) : Here M s (C-Z) :=
  ⟨fun v hv i A => (h.away v hv i A).sub_right (k.away v hv i A),
    fun Y hy => (h.made Y hy).sub_left (k.made Y hy)⟩

theorem Here.mul (h : Here M s C) (k : Here M s Z) : Here M s (C*Z) :=
  ⟨fun v hv i A => (h.away v hv i A).mul_right (k.away v hv i A),
    fun Y hy => (h.made Y hy).mul_left (k.made Y hy)⟩

theorem Here.propagate (h : Here M s C) : Here M s (exp C) :=
  ⟨fun v hv i A => (h.away v hv i A).exp_right,fun Y hy => (h.made Y hy).exp_left⟩

theorem Here.sum {α : Type} (A : Finset α) {f : α → CM κ} (h : ∀ i ∈ A, Here M s (f i)) :
    Here M s (∑ i ∈ A, f i) :=
  ⟨fun v hv i B => Commute.sum_right _ _ _ fun j hj => (h j hj).away v hv i B,
    fun Y hy => Commute.sum_left _ _ _ fun j hj => (h j hj).made Y hy⟩

end Wire

end Cellar
end Mol
end Plaquette
