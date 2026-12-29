module

public import Plaquette.SeedCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the first variation after integrating exactly one block. Control every other connected choice by a higher power. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}


theorem change_add (j k : ℕ) (F G : Batch n) :
    changeT j k (F+G) = changeT j k F + changeT j k G := by
  have hh : tensor j k (F+G) 0 false false =
      tensor j k F 0 false false + tensor j k G 0 false false := by
    simp only [tensor,atSite,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : Coarse.valid j X 0 <;>
      simp [funded,hx,axisWeight,roll,Test.amplitude,act_add,mul_add]
  rw [changeT,changeT,changeT,hh,Complex.add_re,add_mul]

theorem Catalogue.delta (w : Catalogue a s H L E W c e)
    (g : Stretch a (lengthR k)) (z : Wide n 0 k (lengthR k))
    (hs : a ≤ s) (hu : s ≤ 2*a) (hm : Uniform 0 (second s H L E W c e)) :
    |changeT 0 k (feed s 0 0 H L E W c) - changeT 0 k (first s L E W c e)| ≤ phase a := by
  have hw := w.tail g.big hs hu
  rw [split_feed w.degrees,change_add,add_sub_cancel_left]
  exact ((g.setup hs z).increase hw (hm.isotropic k z.patch hw.support)).trans
    ((g.big.axis.mul (g.big.power _)).le (show (5:ℤ)+(-3700) ≤ -2004 by decide))

end Seed
end Plaquette
