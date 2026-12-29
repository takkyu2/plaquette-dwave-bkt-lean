module

public import Plaquette.Glen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The relative field is tame on a patch about the shared pole. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}


theorem tame (hx : reach0 j < R (o-x)) (hy : reach0 j < R (o-y))
    (hu : shortBand n (j+1) u) (hv : shortBand n (j+1) v) (b : Bool) :
    (Loam.drift (line b o x u) (line b o y v)).Tame j o := by
  let D := Loam.drift (line b o x u) (line b o y v)
  have h₀ := remote_pair hx hy b
  have h₁ (z : Site n) (hz : R (z-o) ≤ 300*spanR j) (i : Bool) :
      |D.field i z| ≤ limit j := by
    unfold D
    rw [Glen.split,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply]
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (small_slope h₀ hz i) (abs_sub ..)).trans ?_
    linarith only [quarter hu (fst b o x) (fst b x o) i z,quarter hv (fst b o y) (fst b y o) i z]
  have h₂ (z : Site n) (hz : R (z-o) ≤ 150*spanR j) (i l : Bool) :
      |D.field i (z-step l)-D.field i z| ≤ limit j*(lengthR j)⁻¹ := by
    unfold D
    simp only [Glen.split,Pi.add_apply,Pi.sub_apply,Height.constant,add_sub_add_right_eq_sub]
    exact small_change h₀ hz i l
  constructor
  · intro z hz i
    cases i
    · exact h₁ z hz true
    simp only [turn,ite_true,abs_neg]
    exact h₁ z hz false
  intro z hz i l
  cases i
  · exact h₂ z hz true l
  simp only [turn,ite_true,neg_sub_neg]
  rw [abs_sub_comm]
  exact h₂ z hz false l

theorem region_same (hx : d+reach0 j < R (o-x)) (b : Bool) (u : Winding)
    (hs : X ⊆ square o d) :
    (line b o x u).remote j X ↔ ∀ a ∈ X, reach0 j < R (a-o) := by
  have h : o ≠ x := fun e => by rw [e,sub_self,R_zero] at hx;omega
  have eq : (line b o x u).faults = {o,x} := by
    cases b
    · simp [line,wireData,fst,faultsOf,h.symm,pair_comm]
    simp [line,wireData,fst,faultsOf,h]
  rw [remote,eq]
  refine ⟨fun hn a ha => hn _ ha _ (mem_insert_self ..),?_⟩
  intro hn a ha y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hn _ ha
  have hxy : y = x := mem_singleton.mp hy
  subst y
  have hu := mem_square.mp (hs ha)
  have hl := chain_dist o a x
  rw [reverse_dist o a] at hl
  change reach0 j < _
  omega

end Glen
end Coarse
end Plaquette
