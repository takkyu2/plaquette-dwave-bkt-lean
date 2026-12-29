module

public import Plaquette.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! No loops or duplicate unoriented edges on subdivisions of length at least three. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

theorem start_idx (h : start p = start t) : p.2 = t.2 :=
  Fin.ext (by simpa only [start_level] using congrArg level h)

theorem finish_idx (h : finish p = finish t) : p.2 = t.2 := by
  have he := congrArg level h
  rw [finish_level,finish_level] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem start_unique (hs : start p = start t) (ha : p.1.2 = t.1.2) : p = t :=
  Prod.ext (Prod.ext (congrArg (fun v : Point n r => v.1) hs) ha) (start_idx hs)

theorem finish_unique (hf : finish p = finish t) (ha : p.1.2 = t.1.2) : p = t := by
  have he := finish_idx hf
  rcases p with ⟨e,i⟩
  rcases t with ⟨f,j⟩
  change i = j at he
  subst j
  cases i using Fin.lastCases with
  | last =>
    rw [finish_last,finish_last,joint_inj,tip,tip] at hf
    change e.2 = f.2 at ha
    rw [ha] at hf
    rw [show e = f from Prod.ext (add_right_cancel hf) ha]
  | cast k =>
    rw [finish_next,finish_next,middle_inj] at hf
    rw [hf.1]

theorem start_diff (hr : 2 ≤ r) (p : Leg n r) : start p ≠ finish p := by
  intro h
  have he := congrArg level h
  rw [start_level,finish_level] at he
  split at he <;> omega

theorem no_flip (hr : 2 ≤ r) (h : start p = finish t) (k : finish p = start t) : False := by
  have h₁ := congrArg level h
  have h₂ := congrArg level k
  rw [start_level,finish_level] at h₁
  rw [finish_level,start_level] at h₂
  split at h₁ <;> split at h₂ <;> omega

theorem both_eq (hr : 2 ≤ r) (h : start p = start t) (k : finish p = finish t) : p=t := by
  have he := start_idx h
  rcases p with ⟨e,i⟩
  rcases t with ⟨f,j⟩
  change i = j at he
  subst j
  cases i using Fin.cases with
  | zero =>
    let l : Fin r := ⟨0,by omega⟩
    change finish (e,l.castSucc) = finish (f,l.castSucc) at k
    rw [finish_next,finish_next,middle_inj] at k
    rw [k.1]
  | succ l =>
    rw [start_next,start_next,middle_inj] at h
    rw [h.1]

theorem no_double (hr : 2 ≤ r) :
    Function.Injective (fun p : Leg n r => ({start p,finish p} : Finset (Point n r))) := by
  intro p t he
  dsimp only at he
  have h₁ : start p ∈ ({start t,finish t}:Finset _) := by rw [← he]; simp
  have h₂ : finish p ∈ ({start t,finish t}:Finset _) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with a|a <;> rcases h₂ with b|b
  · exact (start_diff hr p (a.trans b.symm)).elim
  · exact both_eq hr a b
  · exact (no_flip hr a b).elim
  exact (start_diff hr p (a.trans b.symm)).elim

end Track
end Plaquette
