module

public import Plaquette.Square
public import Plaquette.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Cardinalities, absence of duplicate shifts and bipartition in the zero-diagonal case. -/

@[expose] public section
noncomputable section
open Finset

namespace Plaquette

theorem card_bead (r : ℕ) : Fintype.card (Bead r) = 2*r+1 := by
  simp [Bead, Fintype.card_prod]

theorem card_copy (m : ℕ) : Fintype.card (Copy m) = 2*(m+1) := by
  rw [Fintype.card_prod, Fintype.card_bool, ZMod.card]

namespace Square

variable {r m q : ℕ}

theorem card_orb (r m : ℕ) :
    Fintype.card (Orb r m) = 4 * (2*(m+1)) * (2*r+1) := by
  rw [Fintype.card_prod, card_bead, Fintype.card_prod, card_copy, Fintype.card_fin]
  ring

theorem card_mode (r m n : ℕ) :
    Fintype.card (Mode n (Orb r m)) = 2 * (4 * (2*(m+1)) * (2*r+1)) * side n ^ 2 := by
  rw [Fintype.card_prod, card_site, Fintype.card_prod, card_orb, Fintype.card_bool]
  ring

theorem card_channel (m q : ℕ) :
    Fintype.card (Channel m q) = 4 * (2*(m+1)) * (2*q) := by
  rw [Fintype.card_prod, card_copy, Fintype.card_prod, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

theorem offset_inj (h : 2*q+1 < m+1) :
    Function.Injective (fun p : Bool × Fin q => offset m p.1 p.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  have v (k : Fin q) : (((k.val+1 : ℕ) : ZMod (m+1))).val = k.val+1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have w (k l : Fin q) : ((k.val+1 : ℕ) : ZMod (m+1)) ≠ -((l.val+1 : ℕ) : ZMod (m+1)) := by
    intro he
    have hh := eq_neg_iff_add_eq_zero.mp he
    rw [← Nat.cast_add] at hh
    have hz := congrArg ZMod.val hh
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hz
    omega
  cases s <;> cases t <;> simp only [offset, Bool.false_eq_true, ite_false, ite_true, neg_inj] at e
  · exact Prod.ext rfl (Fin.ext (by have := congrArg ZMod.val e; rw [v,v] at this; exact Nat.succ.inj this))
  · exact False.elim (w j i e.symm)
  · exact False.elim (w i j e)
  · exact Prod.ext rfl (Fin.ext (by have := congrArg ZMod.val e; rw [v,v] at this; exact Nat.succ.inj this))

theorem mate_inverse (a : Copy m) (s : Bool) (i : Fin q) :
    mate (mate a s i) (!s) i = a := by
  have h : offset m (!s) i = -offset m s i := by cases s <;> simp [offset]
  simp only [mate, Bool.not_not, h, add_neg_cancel_right, Prod.mk.eta]

theorem wire_color (t : ℝ) (z z' : Bead r) (e : Channel m q) :
    color (wire t z z' e).1 ≠ color (wire t z z' e).2.1 := by
  rcases e with ⟨⟨s,j⟩,b,i,v⟩
  cases s <;> simp [wire, mate, color]

theorem inner_color (g lam : ℝ) (e : Inside r m q)
    (h : (inside 0 g lam e).2.2 ≠ 0) :
    color (inside 0 g lam e).1 ≠ color (inside 0 g lam e).2.1 := by
  rcases e with ⟨z,⟨s,j⟩,v|v⟩ | ⟨z,i,j,v⟩ | ⟨a,i,e⟩
  · have hstep (b : Bool) (k : Fin 4) : xor b (decide (k.val % 2 = 1)) ≠
        xor b (decide ((k+1).val % 2 = 1)) := by revert b k; decide
    exact hstep _ _
  · exact False.elim (h rfl)
  · simp [inside, color]; rfl
  · exact wire_color _ _ _ _

theorem budget_eq (r m q : ℕ) (U d g lam μ : ℝ) :
    budget (model r m q U d g lam μ) =
      2 * (4 * (2*((m:ℝ)+1)) * (2*q)) * |lam * weak m g| := by
  have hw (a : Bool) (e : Channel m q) :
      ((model r m q U d g lam μ).outer a e).2.2 = lam * weak m g := rfl
  simp only [budget, hw, sum_const, card_univ, card_channel, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end Square
end Plaquette
