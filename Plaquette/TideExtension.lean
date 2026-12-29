module

public import Plaquette.TideVaryPair
public import Plaquette.CanopyQuota
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Identification of a polynomial derivative with a bilinear pair test. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

open Hedge
open Crystal.Canopy (data)
variable [Nonempty κ]

omit [Fintype I] [Nonempty κ] in
theorem fresh_all {s : Fock I} {i : I} (h : i ∉ s) :
    univ.map (fresh h) = insert i s := by
  ext j
  rw [Finset.mem_map,Finset.mem_insert]
  constructor
  · rintro ⟨_ | k,_,rfl⟩
    · exact Or.inl rfl
    exact Or.inr k.property
  rintro (rfl|hj)
  · exact ⟨none,mem_univ _,rfl⟩
  exact ⟨some ⟨j,hj⟩,mem_univ _,rfl⟩

def evalPair (y : Duo κ α → Sq κ) (A : Duo κ α) : ℂ := (y A).trace

theorem extend (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (s : Fock I) (i : I) :
    Hedge.tag i (data H l F) s =
      evalPair (varyPair H l (fun j : s => F j)) (F i) := by
  rw [Hedge.tag_at,evalPair,varyPair]
  split
  · next hi =>
    rw [repeated H (i:=none) (j:=some (⟨i,hi⟩:s)) (by simp) rfl,trace_zero,Complex.ofReal_zero]
  next hi =>
    rw [data,moment,← fresh_all hi,packet_map]
    have he : F ∘ fresh hi = added (fun j : s => F j) (F i) := by
      funext x; cases x <;> rfl
    rw [he]

def integralPair (F : I → Duo κ α) (u : I → ℂ) (y : Duo κ α → Sq κ) :=
  ∑ i, u i * evalPair y (F i)

theorem evaluate (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (u : I → ℂ) (s : Fock I) :
    Hedge.act u (data H l F) s = integralPair F u (varyPair H l (fun j : s => F j)) := by
  simp only [act_at,extend,integralPair]

end Tide
end Surface
end Plaquette
