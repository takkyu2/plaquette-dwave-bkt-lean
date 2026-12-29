module

public import Plaquette.MolProgressMark
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A shift pairs two endpoint labels. Both update even for a disabled bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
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

def flipAt (D : Finset E) (e : E) (W : Finset E) := decide (e ∈ D ∪ W)

def opened (G : RouteMap V E) (S : Shifts J O) (e : E)
    (o : O × Fin 6) (x : V) : Equiv.Perm (Tag J) :=
  if x = G.src e then Equiv.refl _ else S.image o.1

def blocked (P : Tuning) (F : V → ℕ → Tag J) (v : V) := stash (F v) P.p

def liftPair (P : Tuning) (L : Seating V J ρ) (v u : V) (i j : Tag J) (c : Fin 6) (on : Bool) :=
  plant L v (P.moveCell i (send c) on) * plant L u (P.moveCell j (receive c) on)

def actPair (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (D : Finset E) (e : E) (o : O × Fin 6) (i : Tag J) : Batch E (Fock ρ) :=
  fun W => liftPair P L (G.src e) (G.dst e) i (S.image o.1 i) o.2 (flipAt D e W)

theorem flip_local (hv : v ∈ G.ends e) (D I : Finset E) :
    localSwitch I G v (flipAt D e) := by
  intro U hu W hw h
  by_cases he : e ∈ I
  · simp [flipAt,h e he hv]
  simp [flipAt,mt (@hu e) he,mt (@hw e) he]

theorem flip_fixed (hi : ∀ e ∈ I, Disjoint (G.ends e) T) (hv : v ∈ G.ends e)
    (D : Finset E) (ht : v ∈ T) (W : Finset E) (hw : W ⊆ I) :
    flipAt D e W = flipAt D e ∅ := by
  have hn : e ∉ W := fun he => disjoint_left.mp (hi e (hw he)) hv ht
  simp [flipAt,hn]

omit [Fintype J] [DecidableEq O] [Fintype O] [DecidableEq E] in
theorem twin_update (P : Tuning) (F : V → ℕ → Tag J) (s : V → Seen (Tag J))
    (G : RouteMap V E) (S : Shifts J O) (e : E) (o : O × Fin 6) (i : Tag J) :
    update P F (update P F s (G.dst e) (S.image o.1 i)) (G.src e) i =
    reload (blocked P F) (opened G S e o) (G.ends e) s i := by
  funext x
  by_cases h : x = G.src e
  · subst x; simp [update,reload,RouteMap.ends,opened,blocked,G.diff e]
  by_cases k : x = G.dst e
  · subst x; simp [update,reload,RouteMap.ends,opened,blocked,h]
  simp [update,reload,RouteMap.ends,h,k]


open scoped Matrix.Norms.Operator in
omit [DecidableEq O] in
theorem Regular.step [Fintype E] (hP : Regular P J O δ R σ) (hd : Disjoint A T)
    (hQ : Controlled (plate L) T Z r Q) (hi : ∀ e ∈ I, Disjoint (G.ends e) T)
    {B : Finset E} (he : G.Contains (A ∪ T) B) (D : Finset E) (F : V → ℕ → Tag J) (S : Shifts J O) :
    Stable (Session P G L F A T I Q) B G.ends (blocked P F) (opened G S)
      (actPair P G S L D) 9 := by
  intro t C b s hC e he' o i
  have hs : G.src e ∈ G.ends e := by simp [RouteMap.ends]
  have ht : G.dst e ∈ G.ends e := by simp [RouteMap.ends]
  have hu := hP.pulse hd hQ hC (he _ he' ht) (S.image o.1 i) (receive o.2)
    (flip_local ht D I) (flip_fixed hi ht D)
  have hv := hP.pulse hd hQ hu (he _ he' hs) i (send o.2)
    (flip_local hs D I) (flip_fixed hi hs D)
  rw [twin_update,show (3:ℝ)*(3*b) = 9*b by ring] at hv
  have hj : actPair P G S L D e o i * C =
      fun W => plant L (G.src e) (P.moveCell i (send o.2) (flipAt D e W)) *
        (plant L (G.dst e) (P.moveCell (S.image o.1 i) (receive o.2) (flipAt D e W)) * C W) :=
    funext fun W => Matrix.mul_assoc ..
  rw [hj]
  exact hv

end Cellar.Wire
end Mol
end Plaquette
