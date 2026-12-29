module

public import Plaquette.PictureSave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transformation of the root-summed second moments at each new position. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Picture
variable (e : Picture n)

theorem second_go (k : ℕ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) (hx : X ∈ labels n j) (o : Site n) (i l : Bool) :
    funded j (axisWeight j k F (e.dir i) (e.dir l)) (e.label X) (e.site o) =
      sign (e.rev i) * sign (e.rev l) * e.value (funded j (axisWeight j k F i l) X o) := by
  by_cases hv : valid j X o
  · have ht : On X (margin j+2) (roll j k (F X)) := (hp _ hx).diagonal _
    have hi := e.coefficient (small_of_tiles hv.1 hv.2) ha ht i l
    simp only [funded,e.eligible,hv,ite_true,axisWeight,hc X hx,e.move,e.share_go,hi,map_mul]
    ring
  simp [funded,e.eligible,hv]

theorem moment_go (k : ℕ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) (o : Site n) (i l : Bool) :
    tensor j k F (e.site o) (e.dir i) (e.dir l) =
      sign (e.rev i) * sign (e.rev l) * e.value (tensor j k F o i l) := by
  unfold tensor atSite
  conv_lhs => rw [← e.all_labels j,pass_sum]
  rw [map_sum,mul_sum]
  exact sum_congr rfl fun X hx => e.second_go k hc ha hp hx o i l

end Picture

end Coarse
end Plaquette
