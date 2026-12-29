module

public import Plaquette.ElbowFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! All signed frames for the same two-arm measurement give identical unprojected current sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}


theorem reflected (l : Form) (hf : Covariant F) (i b c : Bool) :
    atFrame l F 0 false ((!i) ^^ b) false ((!(turn l i)) ^^ c) =
      atFrame l F 0 false b false c := by
  have he := transition (Track.reflected n) l hf 0 i b false c
  rw [at_main_axis l hf,at_main_axis l hf (0:Site n) i] at he
  exact he

theorem free_right (l : Form) (hf : Covariant F) (b c : Bool) :
    atFrame l F 0 false b false c = atFrame l F 0 false b false false := by
  cases c
  · rfl
  cases hl : l.bend
  · simp only [atFrame,uncut,jump,other,hl,first,Bool.false_eq_true,ite_false]
  simpa [turn,hl] using reflected l hf true b false

theorem free_frame (l : Form) (hf : Covariant F) (x : Site n) (i b s c : Bool) :
    atFrame l F x i b s c = atFrame l F 0 false false false false := by
  rw [at_main_axis l hf,free_right l hf]
  cases b
  · rfl
  have he := reflected l hf false false false
  rw [free_right l hf] at he
  exact he

theorem same (l : Form) (hf : Covariant F) (p q : Mark n) :
    uncut l F p = uncut l F q := by
  have e (r : Mark n) : uncut l F r = atFrame l F 0 false false false false := by
    have h := free_frame l hf (pole r.1) r.1.1.2 r.1.2.1 (sign r.1) r.2
    rw [atFrame,recover] at h
    exact h
  exact (e p).trans (e q).symm

end Elbow
end Plaquette
