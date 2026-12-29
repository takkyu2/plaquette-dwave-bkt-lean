module

public import Plaquette.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Two transverse reflection sums reduce the complete contact loss to one pair of cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos length_card)
variable (a : Fin 3)


theorem isolate {b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ i, i = a ∨ i = b ∨ i = c) (u s t : Cycle d) :
    ∃ x, stripAt c t (stripAt b s (sheetAt a u)) = atomAt x := by
  let x : Grid 3 d := fun j => if j = a then u else if j = b then s else t
  have hx : x a = u ∧ x b = s ∧ x c = t := by simp [x,hab.symm,hac.symm,hbc.symm]
  refine ⟨x,?_⟩
  funext y
  by_cases he : x = y
  · subst y
    simp [stripAt,sheetAt,hx.1,hx.2.1,hx.2.2,atomAt]
  rw [atomAt,ite_eq_right he]
  unfold stripAt sheetAt
  split_ifs with H₁ H₂ H₃
  · exfalso; apply he
    funext j
    rcases hall j with hj|hj|hj <;> subst j <;>
      first | exact hx.1.trans H₃.symm | exact hx.2.1.trans H₂.symm | exact hx.2.2.trans H₁.symm
  all_goals rfl

theorem isolated_pair {b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ i, i = a ∨ i = b ∨ i = c) (u v s t : Cycle d) :
    ∃ x y, stripAt c t (stripAt b s (sheetAt a u - sheetAt a v)) = atomAt x - atomAt y := by
  obtain ⟨x,hx⟩ := isolate a hab hac hbc hall u s t
  obtain ⟨y,hy⟩ := isolate a hab hac hbc hall v s t
  refine ⟨x,y,?_⟩
  rw [← hx,← hy]
  funext z
  by_cases hb : z b = s <;> by_cases hc : z c = t <;> simp [stripAt,hb,hc]

theorem plane_lower {Q : Profile 3 d → ℝ} (h : Reflections Q)
    {r : ℝ} (h₀ : ∀ x y, -r ≤ Q (atomAt x - atomAt y)) (u v : Cycle d) :
    -r/length d^2 ≤ Q (plane a u - plane a v) := by
  obtain ⟨b,c,hab,hac,hbc,hall⟩ := three_axes a
  let f := sheetAt a u - sheetAt a v
  have hh (s t : Cycle d) : -r ≤ Q (stripAt c t (stripAt b s f)) := by
    obtain ⟨x,y,hx⟩ := isolated_pair a hab hac hbc hall u v s t
    unfold f; rw [hx]; exact h₀ x y
  have he := (sum_le_sum (s := univ) fun s _ =>
    (sum_le_sum (s := univ) fun t _ => hh s t).trans
      (split_lower h c ((side_invariant a hac u v).strip hbc s))).trans
       (split_lower h b (side_invariant a hab u v))
  simp only [sum_const,card_univ,nsmul_eq_mul,length_card] at he
  rw [plane,plane,← smul_sub,h.smul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hp := length_pos d
  exact le_of_eq (by rw [show (3:ℕ)-1 = 2 from rfl]; field_simp)
end Layer


end Crystal
end Plaquette
