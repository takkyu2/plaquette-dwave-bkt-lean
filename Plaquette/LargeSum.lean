module

public import Plaquette.FiberSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full nonlinear bound in a ball of the new scale, with the amplification factor still free. -/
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


variable [DecidableEq α] {r t : ℝ}
    (c : Room j k b r M D X₀ m w)
    (hm : ∀ x ∈ D, Move j (X₀ x) (Y₀ x))

include c hm

theorem Room.large (ht : 1 ≤ t) (hs : enough b r t M) (o : Site n) :
    t^2 * ∑ A ∈ around (zones (graph (reach k) Y₀) D) (region Y₀) (spanR k) o,
      charge k r (region Y₀ A) * budget (mid k X₀) D w m A ≤
      4 * (grow b * (3*r*t*M)) := by
  let G := graph (reach k) Y₀
  let S := around (zones G D) (region Y₀) (spanR k) o
  let W := around D X₀ (spanR k) o
  have hz := c.wide.toZoom
  have hv : ∀ x ∈ D, ∀ y ∈ D, (edgeGas j k X₀).hit x y → G.hit x y :=
    fun _ hx _ hy he => (hm _ hx).clash (hm _ hy) hz.scale_lt.le (thin_edge (G:=mid k X₀) (pred:=small j X₀) he)
  have ha := c.inflated ht
  have he := (c.pay ht hs).high (H:=G) (S:=S) (W:=W) (ha.contacts hz hm hs) hv (filter_subset ..)
    (fun _ h => zone_root (fun _ hx => (hm _ hx).sub) h) (fringe (mid k X₀) D)

  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left ((ha.zoom hz).bound o) (by norm_num)))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  refine sum_le_sum fun A hA => ?_
  have hu := (mem_zones.mp (mem_around.mp hA).1).1
  refine le_trans (mul_le_mul_of_nonneg_right
    (charge_moved c.heavy' k (A:=A) (fun _ hx => (hm _ (hu hx)).sub))
    (budget_pos c.costs hu _ _)) ?_
  rw [thin_budget c.active hu]
  exact le_rfl

theorem Room.sum (ht : 1 ≤ t) (hs : enough b r t M)
    (hg : ∀ x ∈ D, Y₀ x ∈ labels n k) (o : Site n) :
    t^2 * ∑ X ∈ around (labels n k) id (spanR k) o,
      paidRate k r id (mass (mid k X₀) D Y₀ k w m) X ≤ 4 * (grow b * (3*r*t*M)) := by
  have hd (A : Finset α) (ha : A ∈ zones (graph (reach k) Y₀) D) :
      region Y₀ A ∈ labels n k := mem_labels.mpr (link_region (fun _ hx =>
        mem_labels.mp (hg _ ((mem_zones.mp ha).1 hx))) (mem_zones.mp ha).2)
  simp only [paidRate,id_eq,mass]
  rw [sum_press hd]
  exact c.large hm ht hs o

end Coarse
end Plaquette
