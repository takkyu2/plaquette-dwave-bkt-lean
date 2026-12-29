module

public import Plaquette.TidePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Changing the number of terms in a decomposition of a finite complex source. -/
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

def pushSet (e : I ↪ J) : Fock I ↪ Fock J where
  toFun s := s.map e
  inj' := by
    intro s t he
    ext i
    simpa using (Finset.ext_iff.mp (show s.map e = t.map e from he) (e i))

variable [Nonempty κ]

theorem supported (H : α → Sq κ) (l : List α) (G : J → Duo κ α)
    (e : I ↪ J) (w : J → ℂ) (h : ∀ j, (∀ i, e i ≠ j) → w j = 0) :
    Grove.series H l G w = Grove.series H l (G ∘ e) (w ∘ e) := by
  rw [Grove.series,← sum_subset (subset_univ (univ.map (pushSet e))) (by
    intro s _ hs
    have hh : ∃ j ∈ s, ∀ i, e i ≠ j := by
      by_contra! hn
      let t := univ.filter fun i => e i ∈ s
      apply hs
      refine Finset.mem_map.mpr ⟨t,mem_univ _,?_⟩
      change t.map e = s
      ext j
      rw [Finset.mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
      intro hj
      obtain ⟨i,rfl⟩ := hn j hj
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    obtain ⟨j,hj,hj'⟩ := hh
    rw [mon,prod_eq_zero hj (by simp [h j hj']),zero_mul]),sum_map]
  simp only [Grove.series,pushSet,Function.Embedding.coeFn_mk,mon,prod_map,moment,
    packet_map,Pi.neg_apply,Function.comp_apply]

theorem change (H : α → Sq κ) (l : List α)
    (F : I → Duo κ α) (G : J → Duo κ α) (u : I → ℂ) (v : J → ℂ)
    (h : ∀ y, Test y → integralPair F u y = integralPair G v y) :
    Grove.series H l F u = Grove.series H l G v := by
  let A := Sum.elim F G
  let left := Sum.elim u (fun _ : J => (0:ℂ))
  let right := Sum.elim (fun _ : I => (0:ℂ)) v
  let e : I ↪ I ⊕ J := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  let f : J ↪ I ⊕ J := ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩
  have hu := supported H l A e left (by
    rintro (i|j) ho
    · exact (ho i rfl).elim
    rfl)
  have hv := supported H l A f right (by
    rintro (i|j) ho
    · rfl
    exact (ho j rfl).elim)
  refine hu.symm.trans ((same_series H l A left right ?_).trans hv)
  intro y hy
  simpa [A,left,right,integralPair,Fintype.sum_sum_type] using h y hy

end Tide
end Surface
end Plaquette
