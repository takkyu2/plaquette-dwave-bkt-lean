module

public import Plaquette.RainPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Changing an endpoint by one bond. A finite difference marks the bond whether it was originally present or absent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

def merge (a : ℝ) (e : Bond n) (F : Errors n) (A : Part n) (u : Current n) :=
  F A u + base a (u e) * F (A.erase e) (cut (A.erase e) u)

def move (a δ : ℝ) (e : Bond n) (c : ℤ) (F : Errors n) (A : Part n) (u : Current n) :=
  if e ∈ A then δ * merge a e F A (u - Pi.single e c) else F A u

theorem minus_on (he : e ∈ A) (hu : On A u) (c : ℤ) : On A (u - Pi.single e c) := by
  intro f hf
  have hn : f ≠ e := fun h => hf (h ▸ he)
  simp [hu _ hf,hn]

theorem merge_union (hf : Inputs F) (h : Apart (near n) A B) (he : e ∈ A)
    (hu : On A u) (hv : On B v) :
    merge a e F (A∪B) (u+v) = merge a e F A u * F B v := by
  have hn := disjoint_left.mp h.disjoint he
  have heq : (A∪B).erase e = A.erase e ∪ B := by
    ext f
    by_cases hh : f=e
    · simp [hh,hn]
    simp [hh]
  have hc : cut (A.erase e ∪ B) (u+v) = cut (A.erase e) u + v := by
    funext f
    by_cases hx : f ∈ B
    · simp [cut,hx,hu f (disjoint_left.mp h.disjoint.symm hx)]
    simp [cut,hx,hv f hx]
  rw [merge,heq,hc,hf.2 _ _ h _ _ hu hv,Pi.add_apply,hv e hn,add_zero,
    hf.2 _ _ (h.sub (erase_subset _ _) (Subset.refl _)) _ _ (cut_on _ _) hv,merge]
  ring

theorem move_left (hf : Inputs F) (h : Apart (near n) A B) (he : e ∈ A)
    (hu : On A u) (hv : On B v) :
    move a δ e c F (A∪B) (u+v) = move a δ e c F A u * move a δ e c F B v := by
  rw [move,ite_eq_left (mem_union_left _ he),add_sub_right_comm,
    merge_union hf h he (minus_on he hu _) hv,move,ite_eq_left he,
    move,ite_eq_right (disjoint_left.mp h.disjoint he),mul_assoc]

theorem input (hf : Inputs F) : Inputs (move a δ e c F) := by
  refine ⟨by simp [move,hf.1],fun A B h u v hu hv => ?_⟩
  by_cases he : e ∈ A
  · exact move_left hf h he hu hv
  by_cases he' : e ∈ B
  · rw [union_comm,add_comm,move_left hf h.symm he' hv hu,mul_comm]
  simp [move,he,he',hf.2 _ _ h _ _ hu hv]

open Coarse.Background

def Safe (x z : Site n) (e : Bond n) :=
  ∀ A : Part n, Height.Far reachFactor (region Seed.seats A) (faultsOf x z) → e ∉ A

theorem agree (h : Common x z F H) (he : Safe x z e) : Common x z F (move a δ e c H) := by
  intro A hA hg u hu
  rw [move,ite_eq_right (he _ hg)]
  exact h _ hA hg u hu

end Ferry
end Plaquette
