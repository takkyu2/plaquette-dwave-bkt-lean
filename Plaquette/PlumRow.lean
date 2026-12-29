module

public import Plaquette.PlumBond

/-! Propagating the full electron algebra along a strip. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

variable {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  {R : Subalgebra ℝ (Op (Row d W))}

def Past (R : Subalgebra ℝ (Op (Row d W))) (j : Fin (d+1)) :=
  ∀ i : Fin (d+1), i ≤ j → ∀ w, Held R (i,w)

theorem Past.present {j : Fin (d+1)} (h : Past R j) (w : W) : Held R (j,w) := h _ le_rfl _

theorem Past.in_row {j : Fin (d+1)} (h : Past R j) (i : Fin (d+1)) (w v u : W) :
    Linked R (j,w) (i,v) (i,u) := by
  rcases le_or_gt i j with he|he
  · exact .inl ⟨h _ he _,h _ he _⟩
  exact .inr ⟨fun e => he.ne (congrArg Prod.fst e),fun e => he.ne (congrArg Prod.fst e)⟩

theorem Past.next {j : Fin d} (h : Past R j.castSucc) (i : Fin d) (hne : i ≠ j) (w v u : W) :
    Linked R (j.castSucc,w) (i.castSucc,v) (i.succ,u) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with he|he
  · exact .inl ⟨h i.castSucc (Fin.le_def.mpr he.le) _,h i.succ (Fin.le_def.mpr he) _⟩
  right
  constructor <;> intro e <;> have hv := congrArg (fun z => (z.1 : Fin (d+1)).val) e <;>
    simp only [Fin.val_succ,Fin.val_castSucc] at hv <;> omega

theorem propagate (h₀ : ∀ w, Held R (0,w))
    (h : ∀ j : Fin d, Past R j.castSucc → ∀ w, Held R (j.succ,w)) : ∀ X, X ∈ R := by
  have grow (j : Fin (d+1)) : Past R j := by
    induction j using Fin.induction with
    | zero =>
      intro i hi w
      rw [show i = 0 from le_antisymm hi (Fin.zero_le _)]
      exact h₀ _
    | succ j ih =>
      intro i hi w
      rcases hi.eq_or_lt with rfl|he
      · exact h j ih w
      exact ih i (Fin.le_def.mpr (Nat.le_of_lt_succ he)) w
  exact Held.all fun ⟨j,w⟩ => (grow j).present w

end Plum
end Plaquette
