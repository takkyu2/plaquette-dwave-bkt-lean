module

public import Plaquette.CoarseStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact heat step at packet level. After normalization the result is a gas of connected labels separated at the new length. -/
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


variable [DecidableEq α] (c : Stage s h j k D X₀ Y₀ p u w m)
include c

omit [DecidableEq α] in
theorem Stage.zone (A : Finset α) (ha : A ∈ zones (graph (reach k) Y₀) D) :
    region Y₀ A ∈ labels n k :=
  mem_labels.mpr (link_region (fun _ hx =>
    mem_labels.mp (c.allowed _ ((mem_zones.mp ha).1 hx))) (mem_zones.mp ha).2)

theorem Stage.update (hn : gas (mid k X₀) w D ≠ 0)
    (hp : ∀ x ∈ D, gas (mid k X₀) w {x} ≠ 0) :
    evolve (part n j k) (gas (graph (reach j) X₀) p D) =
      gas (mid k X₀) w D • gas (band n (reach k))
        (press Y₀ u D + errorGas j k D X₀ Y₀ p u w) (labels n k) := by
  have he := c.factor.step (H:=band n (apart k)) (J:=band n (reach k))
    (fun _ _ _ _ => Iff.rfl) c.split hn c.coarser c.zone
    (fun A ha _ _ => region_contact (mem_zones.mp ha).2.1
      (fun _ hx => (c.move _ ((mem_zones.mp ha).1 hx)).live))
  rw [pack_renew hp c.factor.unit,show (fun x => region Y₀ {x}) = Y₀ from funext (region_one _)] at he
  rw [← heat_total]
  exact he

end Coarse
end Plaquette
