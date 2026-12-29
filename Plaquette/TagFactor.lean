module

public import Plaquette.FourFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Disjoint time intervals factor exactly, even for pairs of fields represented by noncommuting matrices. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable (H : α → Sq κ) (o : ι → ℕ) (F : ι → α → Sq κ)

theorem jets_before (u v : List α) (h : ∀ z ∈ u, ∀ i, F i z = 0) (s : Fock ι) :
    jets H o F (u ++ v) s = bareProduct H u * jets H o F v s := by
  induction u with
  | nil => simp [bareProduct]
  | cons z u ih =>
    rw [List.cons_append,jets,free_flow _ _ _ _ _ (fun i _ => h z (by simp) i),
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw)),bareProduct,Matrix.mul_assoc]

theorem jets_idle (u : List α) (h : ∀ z ∈ u, ∀ i, F i z = 0) :
    jets H o F u = rightEnd (bareProduct H u) (origin κ ι) := by
  funext s
  have he := jets_before H o F u [] h s
  rw [List.append_nil,jets] at he
  rw [he,rightEnd_apply,origin]
  split <;> simp

theorem jets_one (z : α) (v : List α) (h : ∀ w ∈ v, ∀ i, F i w = 0) (s : Fock ι) :
    jets H o F (z::v) s = block (H z) o (fun i => F i z) s * bareProduct H v := by
  rw [jets,jets_idle H o F v h,rightEnd_flow,rightEnd_apply,block]

variable (Q : Fin 4 → α → Sq κ)

theorem two_parts (z w : α) (v y : List α)
    (hv : ∀ x ∈ v, ∀ i, Q i x = 0) (hy : ∀ x ∈ y, ∀ i, Q i x = 0)
    (b : Bool) (A B : Bool → Sq κ)
    (ha : ∀ i, Q (slotOf b i) z = A i) (hb : ∀ i, Q (slotOf (!b) i) w = B i)
    (hc : ∀ i, Q (slotOf b i) w = 0) (hd : ∀ i, Q (slotOf (!b) i) z = 0) :
    jets H Fin.val Q (z::(v ++ w::y)) univ =
      twoHeat (H z) A * (bareProduct H v * (twoHeat (H w) B * bareProduct H y)) := by
  have he : ∀ i ∈ zone (!b), Q i z = 0 := by
    intro i hi; obtain ⟨j,rfl⟩ := slot_for _ _ hi; exact hd j
  have hx (t : Fock Bool) (ht : t ≠ ∅) :
      jets H Fin.val Q (v ++ w::y) (prefixTags (slotOf b) (zone (!b)) t) = 0 := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    have hh : slotOf b i ∈ prefixTags (slotOf b) (zone (!b)) t :=
      mem_union_left _ (Finset.mem_map.mpr ⟨_,hi,rfl⟩)
    rw [jets_before H _ _ v _ hv,jets_one _ _ _ _ _ hy,
      block_zero _ _ hh (hc i),zero_mul,mul_zero]
  rw [jets,← slots_all b,(fits_with b).read _ _ A _ ha he hx,jets_before H _ _ v _ hv,
    jets,jets_idle _ _ _ y hy,← slots_single (!b),(fits_empty (!b)).block _ _ B hb rfl]

end Surface
end Plaquette
