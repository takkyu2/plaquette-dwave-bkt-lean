module

public import Plaquette.BinRestrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Factor ordered pairs on disjoint lists of times in either assignment of the four labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {α ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty κ]
variable (H : α → Sq κ) (o : ι → ℕ) (F : ι → α → Sq κ)

theorem series_zero (l : List α) {s : Fock ι}
    {i : ι} (hi : i ∈ s) (he : ∀ w ∈ l, F i w = 0) : jets H o F l s = 0 := by
  let r : ι → ℝ := fun j => if j = i then 0 else 1
  let a := AlgHom.id ℝ (Sq κ)
  have hh : route a r (jets H o F l) = jets H o F l := by
    induction l with
    | nil =>
      funext t
      rw [jets,route_eq,origin]
      split
      · next hz => subst t; simp
      simp
    | cons u l ih =>
      have hf : ∀ j, F j u = r j • a (F j u) := by
        intro j
        by_cases hj : j=i
        · subst j; simp [he u (by simp)]
        simp [a,r,hj]
      rw [jets,exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
        (route_drive a r o (show H u = a (H u) from rfl) hf),
        ih (fun w hw => he w (List.mem_cons_of_mem _ hw))]
  have ht := congrFun hh s
  have hz : ∏ j ∈ s, r j = 0 := prod_eq_zero hi (by simp [r])
  rw [route_eq,hz,zero_smul] at ht
  exact ht.symm

variable (Q : Fin 4 → α → Sq κ)

theorem two_runs (u v w y : List α)
    (hv : ∀ x ∈ v, ∀ i, Q i x = 0) (hy : ∀ x ∈ y, ∀ i, Q i x = 0)
    (b : Bool) (A B : Duo κ α)
    (ha : ∀ x ∈ u, ∀ i, Q (slotOf b i) x = A i x)
    (hb : ∀ x ∈ w, ∀ i, Q (slotOf (!b) i) x = B i x)
    (hc : ∀ x ∈ w, ∀ i, Q (slotOf b i) x = 0)
    (hd : ∀ x ∈ u, ∀ i, Q (slotOf (!b) i) x = 0) :
    jets H Fin.val Q (u ++ (v ++ (w ++ y))) univ =
      jets H Bool.toNat A u univ * (bareProduct H v * (jets H Bool.toNat B w univ * bareProduct H y)) := by
  have he : ∀ x ∈ u, ∀ i ∈ zone (!b), Q i x = 0 := by
    intro x hx i hi; obtain ⟨j,rfl⟩ := slot_for _ _ hi; exact hd x hx j
  have hx (t : Fock Bool) (ht : t ≠ ∅) :
      jets H Fin.val Q (v ++ (w ++ y)) (prefixTags (slotOf b) (zone (!b)) t) = 0 := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    have hh : slotOf b i ∈ prefixTags (slotOf b) (zone (!b)) t :=
      mem_union_left _ (Finset.mem_map.mpr ⟨_,hi,rfl⟩)
    apply series_zero _ _ _ _ hh
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hv _ hz _
    rcases List.mem_append.mp hz with hz|hz
    · exact hc _ hz _
    exact hy _ hz _
  have hm (t : Fock Bool) (ht : t ≠ ∅) :
      jets H Fin.val Q y (prefixTags (slotOf (!b)) ∅ t) = 0 := by
    rw [jets_idle _ _ _ _ hy];simp [rightEnd_apply,origin,prefixTags,ht]
  rw [← slots_all b,(fits_with b).series_read H Q A u _ ha he hx,jets_before H _ _ v _ hv,
    ← slots_single (!b),(fits_empty (!b)).series_read H Q B w y hb (by simp) hm,jets_none]

end Surface
end Plaquette
