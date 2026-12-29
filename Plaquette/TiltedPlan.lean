module

public import Plaquette.TransportTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The comparison plan uses an unshifted scalar on a remote label and no transport at either defect. -/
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
variable (D : Background n) (s h : ℝ) (j k : ℕ) (v : State n) (G : Batch n)

def reference := basic j k v.F v.t

def tilted : Plan n where
  source := G
  scalar X := if D.remote j X then (reference j k v).scalar X else fixed (roll j k (G X))
  give X o := if D.remote j X then shiftBy (D.choose s h j X) ((reference j k v).give X o) else 0

variable {D s h j k v G}

theorem tilted_cash (s h : ℝ) (k : ℕ) (v : State n) (G : Batch n) (hr : D.remote j X) :
    (D.tilted s h j k v G).cash j X = (reference j k v).cash j X := by
  simp [Plan.cash,tilted,hr]

theorem tilted_give (a : D.CanLift s h j) (hx : X ∈ labels n j) (hr : D.remote j X)
    (hu : D.lifted s j X ψ) (k : ℕ) (v : State n) (G : Batch n) (o : Site n) :
    funded j (D.tilted s h j k v G).give X o =
      shiftBy ψ (funded j (reference j k v).give X o) := by
  by_cases hv : valid j X o
  · simp only [funded,hv,ite_true,tilted,hr,reference]
    exact (a.gives hx hv.1 hr).1.give hu hv.2 k v.F v.t
  simp [funded,hv]

theorem tilted_left (a : D.CanLift s h j) (m : D.Matches s j (v.raw j) G)
    (hx : X ∈ labels n j) (hr : D.remote j X) (hu : D.lifted s j X ψ) (k : ℕ) :
    (D.tilted s h j k v G).left j k X = shiftBy ψ ((reference j k v).left j k X) := by
  have hp : (D.tilted s h j k v G).source X = shiftBy ψ ((reference j k v).source X) :=
    m X hx hr ψ hu
  rw [Plan.left,Plan.left,hp,shift_roll,tilted_cash _ _ _ _ _ hr,map_sub,map_sub,
    map_smul,map_one,map_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun o _ => tilted_give a hx hr hu k v G o)
end Background

end Coarse
end Plaquette
