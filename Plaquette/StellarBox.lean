module

public import Plaquette.StellarPrice
public import Plaquette.StellarTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Multiaffine interpolation on the whole exchange window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

def knot (a : Bool) (u v : ℤ) := if a then v else u

theorem at_knots {S : Table} (g : Gram S) (a b c d : Bool) :
    0 ≤ balance (knot a 4 51 / 1000) (knot b 1100 1250 / 1000)
      (knot c 10 110 / 1000) (knot d 620 625 / 1000) (stats S) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact balanced rows0 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows1 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows2 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows3 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows4 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows5 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows6 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows7 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows8 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows9 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows10 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows11 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows12 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows13 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows14 (by constructor <;> norm_num [inputs,liftC]) g
  · exact balanced rows15 (by constructor <;> norm_num [inputs,liftC]) g

theorem line (f : ℝ → ℝ) {x a b : ℝ} (l : a ≤ x) (u : x ≤ b) (p : a < b)
    (h : (b-a)*f x = (b-x)*f a + (x-a)*f b) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    0 ≤ f x := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr p)
  rw [h]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr u) ha) (mul_nonneg (sub_nonneg.mpr l) hb)


theorem between (f : ℝ → ℝ) {x : ℝ} (a b : ℤ) (l : a/1000 ≤ x)
    (u : x ≤ b/1000) (p : a < b)
    (d : ∀ y z, (z-y)*f x = (z-x)*f y + (x-y)*f z)
    (h : ∀ e, 0 ≤ f (knot e a b /1000)) : 0 ≤ f x := by
  exact line f l u (by gcongr) (d _ _) (h false) (h true)

set_option maxHeartbeats 800000 in
theorem five_cells {S : Table} (g : Gram S) {j v w l : ℝ}
    (hj : 0.004 ≤ j ∧ j ≤ 0.051) (hv : 1.10 ≤ v ∧ v ≤ 1.25)
    (hw : 0.01 ≤ w ∧ w ≤ 0.11) (hl : 0.62 ≤ l ∧ l ≤ 0.625) :
    0 ≤ balance j v w l (stats S) := by
  refine between (x := j) (fun z => balance z v w l (stats S)) 4 51
    (by norm_num; linarith [hj.1]) (by norm_num; linarith [hj.2]) (by decide) ?_ ?_
  · intro y z
    unfold balance energy trial first second
    ring
  intro j₀
  let j : ℝ := knot j₀ 4 51 / 1000
  refine between (x := v) (fun z => balance j z w l (stats S)) 1100 1250
    (by norm_num; linarith [hv.1]) (by norm_num; linarith [hv.2]) (by decide) ?_ ?_
  · intro y z
    unfold balance energy trial first second
    ring
  intro v₀
  let v : ℝ := knot v₀ 1100 1250 / 1000
  refine between (x := w) (fun z => balance j v z l (stats S)) 10 110
    (by norm_num; linarith [hw.1]) (by norm_num; linarith [hw.2]) (by decide) ?_ ?_
  · intro y z
    unfold balance energy trial first second
    ring
  intro w₀
  let w : ℝ := knot w₀ 10 110 / 1000
  refine between (x := l) (fun z => balance j v w z (stats S)) 620 625
    (by norm_num; linarith [hl.1]) (by norm_num; linarith [hl.2]) (by decide) ?_ ?_
  · intro y z
    unfold balance energy trial first second
    ring
  intro l₀
  exact at_knots g j₀ v₀ w₀ l₀

end Stellar
end Plaquette
