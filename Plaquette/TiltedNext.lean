module

public import Plaquette.TiltedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Induct the shifted identity on every remote output admitting a lift, independent of its diameter. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
theorem normal_form (p : Plan n) (j k : ℕ) :
    p.next j k = press (place j) (p.output j k) (slots n j) + p.tail j k := by
  rw [Plan.output,press_place]; rfl

theorem reference_next (hi : Isotropic j k v.F) :
    (reference j k v).next j k = (v.advance j k).raw k := by
  rw [reference,hi.next,← Complex.ofReal_add]
  rfl

theorem Matches.next (m : D.Matches s j (v.raw j) G) (a : D.CanLift s h j)
    (z : Zoom n j k b) (hd : 1 ≤ D.radius) (hi : Isotropic j k v.F) :
    D.Matches s k ((v.advance j k).raw k) ((D.tilted s h j k v G).next j k) := by
  rw [← reference_next hi,normal_form,normal_form]
  intro Y _ hr ψ hu
  rw [Pi.add_apply,Pi.add_apply,map_add,tilted_tail a m z hd hr hu,tilted_linear a m z hd hr hu]
end Background

end Coarse
end Plaquette
