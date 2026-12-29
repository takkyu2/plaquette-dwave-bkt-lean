module

public import Plaquette.GroveElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Insert an arbitrary boundary pair first without changing the electronic sign. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}

def first (i x : I) := if x = i then 0 else order x + 1

theorem first_inj (i : I) : Function.Injective (first i) := by
  intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [first,hj,hk,order_injective.eq_iff]

theorem with_order (a : Slice C κ α) (l : List α) (D : I → Duo κ α) (s : Fock I) (n : ℕ)
    {o : I → ℕ} (ho : Function.Injective o) :
    slab a l D s n = a.coefficient (rank o) (duo D) l (both s) n := by
  have he := slab_eq_aux (Function.Embedding.refl I) a l D D s n ho order_injective (fun _ _ => rfl)
  rwa [Finset.map_refl] at he

omit [Fintype I] in
theorem both_insert (s : Fock I) (i : I) :
    both (insert i s) = insert (i,false) (insert (i,true) (both s)) := by
  ext ⟨x,b⟩
  cases b <;> simp [both]

theorem insert_pair (l : List α) (n : ℕ) {i : I} {s : Fock I} (hi : i ∉ s)
    {f : Bool → Signal C α} (hf : Coupled a f (D i)) :
    pairOp l n f *ᵥ slab a l D s n = slab a l D (insert i s) n := by
  let R := a.dilute (dt n)
  let A := markScale (duo D) (dt n)
  let r := rank (first i)
  have hp (x : I × Bool) (hx : x ∈ both s) : r (i,true) < r x := by
    obtain ⟨j,b⟩ := x
    have he : j ≠ i := by rintro rfl; exact hi (mem_product.mp hx).1
    simp [r,rank,first,he]
    omega
  have hh (x : I × Bool) (hx : x ∈ insert (i,true) (both s)) : r (i,false) < r x := by
    have hl : r (i,false) < r (i,true) := by simp [r,rank]
    rcases mem_insert.mp hx with rfl | ht
    · exact hl
    exact hl.trans (hp _ ht)
  have h₀ := Slice.vector_first R r A (fun u => Real.sqrt (dt n) • f false u)
    (i,false) (hf.scale n false) (subdivide n l) _ hh
  have h₁ := Slice.vector_first R r A (fun u => Real.sqrt (dt n) • f true u)
    (i,true) (hf.scale n true) (subdivide n l) _ hp
  rw [pairOp,← mulVec_mulVec,with_order _ _ _ _ _ (first_inj i),
    with_order _ _ _ _ _ (first_inj i),both_insert]
  exact (congrArg (linear l n (f false) *ᵥ ·) h₁).trans h₀

end Grove
end Surface
end Plaquette
