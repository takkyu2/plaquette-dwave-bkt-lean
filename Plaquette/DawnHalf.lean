module

public import Plaquette.ElbowShape
public import Plaquette.ElbowTrace
import Mathlib.Tactic.Abel

/-! Joint translated and reflected arm presentations for prescribed oriented labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open SpinWave
variable {n : ℕ} {x y u v : SpinWave.Point} {l : Form} {i h c : Bool}

def reachPair (l : Form) (i h c : Bool) :=
  arm l.left i h - arm l.right (turn l i) (if l.bend then c else h)

theorem arm_neg (d : ℕ) (i h : Bool) : arm d i (!h) = -arm d i h := by
  cases i <;> cases h <;> simp [arm,stride]

theorem reach_neg (l : Form) (i h c : Bool) :
    reachPair l i (!h) (!c) = -reachPair l i h c := by
  unfold reachPair
  rw [arm_neg,show (if l.bend then !c else !h) = !(if l.bend then c else h) by split <;> rfl,
    arm_neg]
  abel

def represents (l : Form) (x y : SpinWave.Point) :=
  ∀ n, ∃ p : Mark n, first l p = SpinWave.place n x ∧ last l p = SpinWave.place n y

theorem mark_of (he : reachPair l i h c = x-y) : represents l x y := by
  intro n
  let z := SpinWave.place n x - SpinWave.place n (arm l.left i h)
  refine ⟨(branch z i h true,c),?_⟩
  have hp (a b : SpinWave.Point) : SpinWave.place n (a-b) = SpinWave.place n a - SpinWave.place n b := by simp [SpinWave.place]
  have hk := congrArg (SpinWave.place n) he
  rw [reachPair,hp,hp] at hk
  constructor
  · exact (branch_end ..).trans (sub_add_cancel ..)
  change terminal l.right (branch (pole (branch z i h true)) (turn l i)
    (if l.bend then c else h) _) = _
  rw [root,branch_end]
  unfold z
  rw [sub_add,hk,sub_sub_cancel]

theorem mark_both (hxy : x ≠ y) (hd : u-v = x-y ∨ u-v = -(x-y)) :
    ∃ l, Usable l ∧ represents l x y ∧ represents l u v := by
  obtain ⟨l,i,h,c,hl,he⟩ := decompose (sub_ne_zero.mpr hxy)
  change reachPair l i h c = _ at he
  refine ⟨l,hl,mark_of he,?_⟩
  rcases hd with hd|hd
  · exact mark_of (he.trans hd.symm)
  exact mark_of ((reach_neg l i h c).trans ((congrArg Neg.neg he).trans hd.symm))

end Elbow
end Plaquette
