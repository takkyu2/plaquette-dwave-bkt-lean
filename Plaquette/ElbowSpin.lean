module

public import Plaquette.ElbowSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transport the two rays and their relative signs by primal lattice isometries. -/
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

theorem spin_pole (p : Stem.Mark n) : pole (Stem.spin g p) = g.move (pole p) := by
  change (if g.rev p.1 ^^ p.2.1 then tip (onBond π p.1) else (onBond π p.1).1) = _
  rw [pole,apply_ite g.move,g.depart,g.toTip]
  cases g.rev p.1 <;> cases p.2.1 <;> rfl

theorem spin_sign (p : Stem.Mark n) : sign (Stem.spin g p) = (g.time ^^ sign p) := by
  change ((g.rev p.1 ^^ p.2.1) ^^ (direction π p.1.2 ^^ p.2.2)) = _
  rw [g.sign,sign]
  cases g.time <;> cases g.rev p.1 <;> cases p.2.1 <;> cases p.2.2 <;> rfl

theorem spin_terminal (D : ℕ) (p : Stem.Mark n) :
    terminal D (Stem.spin g p) = g.move (terminal D p) := by
  rw [tip_eq,tip_eq,Stem.spin_ray g,apply_ite g.move,g.depart,g.toTip,
    Stem.same_rev g (Stem.ray_dir p D)]
  change (if g.rev p.1 ^^ p.2.1 then _ else _) = _
  cases g.rev p.1 <;> cases p.2.1 <;> rfl

def spin (l : Form) : Mark n ↪ Mark n where
  toFun p := (Stem.spin g p.1,g.rev (0,turn l p.1.1.2) ^^ p.2)
  inj' := by
    rintro ⟨p,b⟩ ⟨q,c⟩ hh
    simp only [Prod.mk.injEq,(Stem.spin g).injective.eq_iff] at hh
    obtain ⟨rfl,hh⟩ := hh
    cases h : g.rev (0,turn l p.1.2) <;> simp [h] at hh <;> rw [hh]

theorem spin_other (l : Form) (p : Mark n) :
    other l (spin g l p) = Stem.spin g (other l p) := by
  let q := other l p
  have hr : g.rev q.1 = g.rev (0,turn l p.1.1.2) := Stem.same_rev g rfl
  have h₁ : pole (Stem.spin g q) = g.move (pole p.1) := by rw [spin_pole];exact congrArg _ (root ..)
  have h₂ : (Stem.spin g q).1.2 = turn l (π.dir p.1.1.2) := by
    change π.dir (turn l p.1.1.2) = _
    unfold turn
    split <;> simp [not_dir]
  have h₃ : sign (Stem.spin g q) = !(g.time ^^ sign p.1) := by
    rw [spin_sign,show sign q = !sign p.1 from branch_sign ..]
    cases g.time <;> simp
  change branch (pole (Stem.spin g p.1)) (turn l (π.dir p.1.1.2)) _ (!(sign (Stem.spin g p.1))) =
    Stem.spin g q
  rw [spin_pole,spin_sign,← recover (Stem.spin g q),h₁,h₂,h₃]
  apply congrArg (fun b => branch _ _ b _)
  change (if l.bend then g.rev (0,turn l p.1.1.2) ^^ p.2 else g.rev p.1.1 ^^ p.1.2.1) =
    (g.rev q.1 ^^ (if l.bend then p.2 else p.1.2.1))
  split
  · rw [hr]
  next hb =>
    rw [Stem.same_rev g (show q.1.2 = p.1.1.2 by change turn l _ = _;simp [turn,hb])]

end Elbow
end Plaquette
