module

public import Plaquette.ShortMoves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Bonds traversed in either direction, with no restriction on self-intersection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


theorem action_triangle {X Y : Pipes d} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : action X X ≤ a^2) (hy : action Y Y ≤ b^2) :
    action (X+Y) (X+Y) ≤ (a+b)^2 := by
  have hh : 2*a*b*action X Y ≤ b^2*action X X + a^2*action Y Y := by
    simp only [action,inner,Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
      by linarith only [sq_nonneg (b*X i z - a*Y i z)]
  rw [action_next]
  have he : action X Y ≤ a*b := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    linarith only [hh,mul_le_mul_of_nonneg_left hx (sq_nonneg b),
      mul_le_mul_of_nonneg_left hy (sq_nonneg a)]
  linarith only [he,hx,hy]

inductive Route (x : Board d) : ℕ → Board d → Prop
  | stay : Route x 0 x
  | next {k y z} : Route x k y → ∀ a, (z = step a y ∨ y = step a z) → Route x (k+1) z

variable {x y z : Board d}

theorem step_add (a : Fin 2) (y z : Board d) : step a (y+z) = step a y + z := by
  funext i
  simp only [step,Pi.add_apply]
  split <;> abel

theorem Route.shift (h : Route x j y) (z : Board d) : Route (x+z) j (y+z) := by
  induction h with
  | stay => exact .stay
  | next _ a e ih =>
    apply ih.next a
    rw [step_add,step_add]
    exact e.imp (fun h => by rw [h]) (fun h => by rw [h])

theorem lane_exists (a : Fin 2) (h : y = step a x ∨ x = step a y) (k : ℕ) :
    ∃ X, Current (pad x k - pad y k) X ∧ action X X ≤ (size d k)⁻¹ ^ 2 := by
  rcases h with rfl|rfl
  · exact ⟨_,pad_lane x k a,lane_price x k a⟩
  · exact ⟨_,(pad_lane y k a).flip,(action_flip _).trans_le (lane_price y k a)⟩

theorem Route.price (h : Route x j y) (k : ℕ) :
    ∃ X, Current (pad x k - pad y k) X ∧
      action X X ≤ (((j:ℝ)+1)*(size d k)⁻¹)^2 := by
  have hp := size_pos d k
  induction h with
  | stay =>
    refine ⟨0,?_,?_⟩
    · intro f; simp [sub_self,inner,action]
    simp only [action,inner,Pi.zero_apply,zero_mul,sum_const_zero]
    exact sq_nonneg _
  | @next j u v _ a e ih =>
    obtain ⟨X,hx,hc⟩ := ih
    obtain ⟨Y,hy,hd⟩ := lane_exists a e k
    refine ⟨_,hx.chain hy, (action_triangle (by positivity) (by positivity) hc hd).trans_eq ?_⟩
    rw [Nat.cast_succ]; ring

theorem Route.link (h : Route x k y) (hk : k ≤ d) :
    ∃ X, Current (pad x k - pad y k) X ∧ action X X ≤ 1 := by
  obtain ⟨X,hx,hc⟩ := h.price k
  refine ⟨X,hx,hc.trans ?_⟩
  have hh := size_pos d k
  have hs : ((k:ℝ)+1)*(size d k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hh,size_of_le hk]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans_eq (one_pow _)

end Sheet

end Crystal
end Plaquette
