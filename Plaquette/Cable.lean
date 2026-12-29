module

public import Plaquette.ISource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! First expand on the segments of each chain. A chain containing a marked segment cannot contribute to a missing edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads
variable {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]
  {A D : Finset E} {S : Finset (E × I)} {e : E}
  {F : Finset (E × I) → ℂ} {G B : E → ℂ}
  {ε δ : ℝ}

def strip (I : Type) [Fintype I] (A : Finset E) := A ×ˢ (univ : Finset I)
def trace (S : Finset (E × I)) := S.image Prod.fst
def row (G : E → ℂ) (S : Finset (E × I)) (e : E) :=
  ∏ i : I, if (e,i) ∈ S then 1 else G e
def blank (B : E → ℂ) (S : Finset (E × I)) (e : E) :=
  if e ∈ trace S then 0 else B e

omit [DecidableEq E] [DecidableEq I] in
@[simp] theorem mem_strip (p : E × I) : p ∈ strip I A ↔ p.1 ∈ A := by simp [strip]
omit [DecidableEq E] in
theorem strip_mono (I : Type) [Fintype I] (h : D ⊆ A) : strip I D ⊆ strip I A :=
  fun p hp => (mem_strip p).mpr (h ((mem_strip p).mp hp))
omit [DecidableEq I] in
theorem trace_sub : trace S ⊆ A ↔ S ⊆ strip I A := by
  constructor
  · intro h p hp
    exact (mem_strip _).mpr (h (mem_image_of_mem _ hp))
  intro h e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact (mem_strip _).mp (h hp)

theorem row_full (G : E → ℂ) (he : e ∉ trace S) :
    row G S e = G e ^ Fintype.card I := by
  have hh (i : I) : (e,i) ∉ S := fun h => he (mem_image_of_mem Prod.fst h)
  simp [row,hh]

theorem row_prod (G : E → ℂ) (D : Finset E) (S : Finset (E × I)) :
    (∏ e ∈ D, row G S e) = ∏ p ∈ strip I D \ S, G p.1 := by
  let f (p : E × I) := if p ∈ S then 1 else G p.1
  have hh : ∏ p ∈ strip I D \ S, f p = ∏ p ∈ strip I D, f p :=
    prod_subset sdiff_subset fun p hp hn => by
      have he : p ∈ S := by by_contra h;exact hn (mem_sdiff.mpr ⟨hp,h⟩)
      simp [f,he]
  simp only [row]
  rw [← prod_product']
  exact hh.symm.trans (prod_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2)

omit [DecidableEq I] in
theorem blank_full (B : E → ℂ) (hs : S ⊆ strip I D) :
    ∏ e ∈ A \ D, blank B S e = ∏ e ∈ A \ D, B e :=
  prod_congr rfl fun _ he => ite_eq_right (mt (fun h => trace_sub.mpr hs h) (mem_sdiff.mp he).2)

omit [DecidableEq I] in
theorem blank_miss (B : E → ℂ) (hs : S ⊆ strip I A) (h : ¬S ⊆ strip I D) :
    ∏ e ∈ A \ D, blank B S e = 0 := by
  obtain ⟨e,he,hd⟩ := not_subset.mp (mt trace_sub.mp h)
  exact prod_eq_zero (mem_sdiff.mpr ⟨trace_sub.mpr hs he,hd⟩) (ite_eq_left he)

def fine (G : E → ℂ) (F : Finset (E × I) → ℂ) (S : Finset (E × I)) :=
  correction (fun p => G p.1) F S

theorem filled (G B : E → ℂ) (F : Finset (E × I) → ℂ) (h : D ⊆ A) :
    Beads.pad B (fun D => F (strip I D)) A D =
      ∑ S ∈ (strip I A).powerset, fine G F S * (∏ e ∈ D, row G S e) *
        ∏ e ∈ A \ D, blank B S e := by
  rw [Beads.pad,← recover (fun p => G p.1) F (strip I D),sum_mul]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset (powerset_mono.mpr (strip_mono I h)) ?_)
  · intro S hs
    rw [row_prod,blank_full B (mem_powerset.mp hs)];rfl
  intro S hs hn
  rw [blank_miss B (mem_powerset.mp hs) (mt mem_powerset.mpr hn),mul_zero]

end Cable
end Plaquette
