module

public import Plaquette.ElbowVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Once all windings are summed, the origin, the two orientations and time reversal can be changed independently. -/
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

open Seed.Pool
variable {π : Coarse.Picture n} (g : Track.Primal π)

def atFrame (l : Form) (F : Family n) (x : Site n) (i b s c : Bool) :=
  uncut l F (branch x i b s,c)

theorem transition (l : Form) (hf : Covariant F) (x : Site n) (i b s c : Bool) :
    atFrame l F (g.move x) (π.dir i) (g.rev (0,i) ^^ b) (g.time ^^ s) (g.rev (0,turn l i) ^^ c) =
      atFrame l F x i b s c := by
  have he := spin_uncut g l hf (branch x i b s,c)
  rw [atFrame,atFrame,← he]
  have hx : Stem.spin g (branch x i b s) = branch (g.move x) (π.dir i)
      (g.rev (0,i) ^^ b) (g.time ^^ s) := by
    rw [← recover (Stem.spin g _),spin_pole,spin_sign,root,branch_sign]
    have hr : g.rev (branch x i b s).1 = g.rev (0,i) := Stem.same_rev g rfl
    change branch _ _ (g.rev (branch x i b s).1 ^^ b) _ = _
    rw [hr]
    rfl
  apply congrArg (uncut l F)
  exact Prod.ext hx.symm rfl

theorem at_zero_site (l : Form) (hf : Covariant F) (x : Site n) (i b s c : Bool) :
    atFrame l F x i b s c = atFrame l F 0 i b s c := by
  have he := transition (Track.transport x) l hf 0 i b s c
  change atFrame l F (0+x) i (false ^^ b) (false ^^ s) (false ^^ c) = _ at he
  simpa only [zero_add,Bool.false_xor] using he

theorem at_zero_time (l : Form) (hf : Covariant F) (x : Site n) (i b s c : Bool) :
    atFrame l F x i b s c = atFrame l F 0 i b false c := by
  rw [at_zero_site l hf]
  cases s
  · rfl
  have he := transition (Track.backward n) l hf 0 i b false c
  change atFrame l F 0 i (false ^^ b) true (false ^^ c) = _ at he
  simpa only [Bool.false_xor] using he

theorem at_main_axis (l : Form) (hf : Covariant F) (x : Site n) (i b s c : Bool) :
    atFrame l F x i b s c = atFrame l F 0 false b false c := by
  rw [at_zero_time l hf]
  cases i
  · rfl
  have he := transition (Track.diagonal n) l hf 0 false b false c
  change atFrame l F _ true (false ^^ b) true (false ^^ c) = _ at he
  rw [at_zero_time l hf] at he
  simpa only [Bool.false_xor] using he

end Elbow
end Plaquette
