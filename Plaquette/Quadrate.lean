module

public import Plaquette.LargeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose the amplification and deduce the polynomial-times-square bound, including the zero-input endpoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


def quadRate (r b : ℝ) := 576*r^2*grow b*crowd b

theorem enough_iff {b r t M : ℝ} : enough b r t M ↔ 48*r*crowd b*M*t ≤ 1 := by
  unfold enough
  constructor <;> intro hh <;> linarith only [hh]

theorem quadRate_pos {r : ℝ} (hr : 1 ≤ r) (hb : 0 < b) : 0 < quadRate r b := by
  have hh := crowd_one hb.le
  unfold quadRate grow
  positivity

theorem nonlinear_arith {r b M N : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (hm : 0 ≤ M)
    (hM : enough b r 1 M)
    (h : ∀ t : ℝ, 1 ≤ t → enough b r t M →
      t^2*N ≤ 4*(grow b*(3*r*t*M))) : N ≤ quadRate r b*M^2 := by
  rcases hm.eq_or_lt with he|he
  · simpa [← he] using h 1 le_rfl hM
  let x := 48*r*crowd b*M
  have hx : 0 < x := by
    have := crowd_one hb.le
    unfold x
    positivity
  have hu : x ≤ 1 := by simpa [x] using enough_iff.mp hM
  have ht : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hu

  have hl := h _ ht (enough_iff.mpr (mul_inv_cancel₀ hx.ne').le)
  rw [inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos hx 2)] at hl
  exact hl.trans_eq (by
    rw [show 4*(grow b*(3*r*x⁻¹*M))*x^2 = 12*grow b*r*M*x by field_simp; ring]
    unfold quadRate x; ring)

variable [DecidableEq α] {r : ℝ}

theorem Room.quadratic (c : Room j k b r M D X₀ m w)
    (hm : ∀ x ∈ D, Move j (X₀ x) (Y₀ x)) (hg : ∀ x ∈ D, Y₀ x ∈ labels n k)
    (hs : enough b r 1 M) :
    LocalSum k (labels n k) id (paidRate k r id (mass (mid k X₀) D Y₀ k w m))
      (quadRate r b*M^2) := by
  have ho := c.heavy'
  refine ⟨mul_nonneg (quadRate_pos ho c.wide.pos).le (sq_nonneg _),fun X _ => ?_,fun o => ?_⟩
  · exact mul_nonneg (charge_pos ho k X).le (press_pos
      (fun _ h => budget_pos c.costs (mem_zones.mp h).1 _ _) _ _)
  exact nonlinear_arith ho c.wide.pos c.localFee.base hs (fun _ ht hu => c.sum hm ht hu hg o)

end Coarse
end Plaquette
