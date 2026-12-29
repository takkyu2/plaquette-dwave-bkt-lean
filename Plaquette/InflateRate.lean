module

public import Plaquette.SumBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit amplified activities for a connected family. A polynomial fee suffices to pay the new weights, the source count, and the neighborhood. -/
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


variable {r t : ℝ}

def extent (j : ℕ) (L : α → Label n) (x : α) := (tiles j (L x):ℝ)
def multiplier (k : ℕ) (r : ℝ) (L : α → Label n) (x : α) := full k r (L x)

theorem inflate_up (z : Wide n j k b) (hr : 9 ≤ r) (ht : 1 ≤ t)
    (ha : X₀ x ∈ labels n j) (hm : 0 ≤ m x) :
    price t (extent j X₀) (multiplier k r X₀) x * m x ≤ inflate j r t X₀ m x := by
  have hu := z.full_cost ha hr
  unfold price multiplier extent inflate paidRate
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (zero_le_one.trans ht))
    hm).trans_eq (by ring)

structure Room (j k : ℕ) (b r M : ℝ) (D : Finset α) (L : α → Label n)
    (m : α → ℝ) (w : α → ℂ) : Prop where
  wide : Wide n j k b
  heavy : 9 ≤ r
  legal : ∀ x ∈ D, L x ∈ labels n j
  costs : ∀ x ∈ D, 0 ≤ m x
  scalar : ∀ x ∈ D, ‖w x‖ ≤ m x
  active : ∀ x ∈ D, ¬small j L x → w x = 0
  localFee : LocalSum j D L (paidRate j r L m) M

def enough (b r t M : ℝ) := crowd b * (3*r*t*M) ≤ 1/16
variable (c : Room j k b r M D X₀ m w)

include c

theorem Room.heavy' : 1 ≤ r := by linarith only [c.heavy]

theorem Room.some (x : α) (hx : x ∈ D) : (X₀ x).Nonempty :=
  (mem_labels.mp (c.legal x hx)).1

theorem Room.inflated (ht : 1 ≤ t) :
    LocalSum j D X₀ (inflate j r t X₀ m) (3*r*t*M) :=
  c.localFee.scale (by have := c.heavy; positivity)

theorem Room.pay (ht : 1 ≤ t) (hs : enough b r t M) :
    Boost (edgeGas j k X₀) D t (multiplier k r X₀) m (extent j X₀)
      (inflate j r t X₀ m) w := by
  have hp := fun x hx => inflate_up (m:=m) c.wide c.heavy ht (c.legal x hx) (c.costs x hx)
  refine ⟨ht,fun _ _ => full_one k _ c.heavy',fun _ _ => Nat.cast_nonneg _,
    c.costs,hp,?_,(c.inflated ht).sparse c.wide.toZoom c.some hs⟩
  intro x hx
  refine le_trans ?_ (hp x hx)
  exact mul_le_mul_of_nonneg_left (c.scalar _ hx) (mul_nonneg (zero_le_one.trans ht)
    (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (full_one k _ c.heavy'))))

variable [DecidableEq α]

theorem Room.nozero (hs : enough b r 1 M) (ha : A ⊆ D) :
    gas (mid k X₀) w A ≠ 0 := by
  have hb := c.pay (t:=1) le_rfl hs
  rw [thin_gas c.active ha]
  exact hb.sparse.nonzero (fun x hx => (le_mul_of_one_le_left
    (norm_nonneg _) (hb.one x hx)).trans (hb.const x hx)) ha

end Coarse
end Plaquette
