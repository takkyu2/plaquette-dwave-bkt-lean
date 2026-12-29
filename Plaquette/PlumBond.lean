module

public import Plaquette.PlumComm

/-! Terms in the reached layer, or terms strictly beyond it. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

def Linked (S : Subalgebra ℝ (Op I)) (i j k : I) :=
  (Held S j ∧ Held S k) ∨ (i ≠ j ∧ i ≠ k)

theorem Linked.split (h : Linked S i j k) :
    (Held S i ∧ Held S j ∧ Held S k) ∨ (i ≠ j ∧ i ≠ k) := by
  rcases h with ⟨hj,hk⟩|he
  · by_cases h₁ : i = j
    · exact .inl ⟨h₁.symm ▸ hj,hj,hk⟩
    by_cases h₂ : i = k
    · exact .inl ⟨h₂.symm ▸ hk,hj,hk⟩
    exact .inr ⟨h₁,h₂⟩
  exact .inr he

theorem Linked.hopping (h : Linked S i j k) : Reach S i (corrHop j k) := by
  rcases h.split with ⟨hi,hj,hk⟩|⟨hj,hk⟩
  · exact Reach.held hi ((Both.mul hj (Both.tr hk)).add (Both.mul hk (Both.tr hj)))
  exact Reach.comm (((isolated order_injective hj).1.comm
    (isolated order_injective hk).2).add_left ((isolated order_injective hk).1.comm
    (isolated order_injective hj).2))

theorem Linked.repulsion (h : Linked S i j k) : Reach S i (hub j k) := by
  rcases h.split with ⟨hi,hj,hk⟩|he
  · exact Reach.held hi ((hj.occ.add hk.occ).sub ((hj.occ.mul hk.occ).scale _))
  have hn (t : I) (h : i ≠ t) : Commute (number t) (create order i) := by
    rw [← occupancy order]
    exact (isolated order_injective h).1.comm (isolated order_injective h).2
  have hj := hn j he.1
  have hk := hn k he.2
  exact Reach.comm ((hj.add_left hk).sub_left ((hj.mul_left hk).smul_left _))

theorem count (h : Held S j ∨ i ≠ j) : Reach S i (number j) := by
  rcases eq_or_ne i j with rfl|hij
  · have hi := h.resolve_right (not_not.mpr rfl)
    exact Reach.held hi hi.occ
  rw [← occupancy order]
  exact Reach.comm ((isolated order_injective hij).1.comm (isolated order_injective hij).2)

end Plum
end Plaquette
