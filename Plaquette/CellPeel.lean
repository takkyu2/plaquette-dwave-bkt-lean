module

public import Plaquette.CellTrace
public import Plaquette.CellJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Factor the trace of a product supported on separate full matrix algebras. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {I R : Type} [Field R] [Fintype I] [DecidableEq I] {D : Finset α}
  {E : α → Matrix I I R →ₐ[R] Matrix κ κ R} {X : α → Matrix I I R} {Z : Matrix κ κ R}

theorem trace_peel [CharZero R] [Nonempty I]
    (L : Matrix I I R →ₐ[R] Matrix κ κ R) (X : Matrix I I R)
    (hc : ∀ A, Commute Z (L A)) :
    (L X * Z).trace = (X.trace / Fintype.card I) * Z.trace := by
  have hh := tracial (E:=L.toLinearMap) (fun A B => map_mul L A B) hc X
  simp only [AlgHom.toLinearMap_apply,map_one,one_mul] at hh
  rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α:=I)),
    mul_comm _ (Fintype.card I:R)]
  exact hh

theorem traced_pack [CharZero R] [Nonempty I]
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ A, Commute (E i A) (E j (X j)))
    (hz : ∀ i ∈ D, ∀ A, Commute Z (E i A)) :
    (pack D (fun i => E i (X i)) * Z).trace =
      (∏ i ∈ D, (X i).trace / Fintype.card I) * Z.trace := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have he : Separate (insert i D) (fun i => E i (X i)) := fun i si j sj ne =>
      h i si j sj ne _
    have hs := subset_insert i D
    have hl := ih (fun a ha b hb => h a (hs ha) b (hs hb)) (fun a ha => hz a (hs ha))
    rw [he.insert_head hi,Matrix.mul_assoc,trace_peel,hl,prod_insert hi,mul_assoc]
    exact fun A => (Commute.mul_left
      (pack_commute (x:=E i A) (fun j hj =>
        h i (mem_insert_self ..) j (hs hj) (by rintro rfl;contradiction) _)).symm
      (hz i (mem_insert_self ..) _))

end Cellar
end Plaquette
