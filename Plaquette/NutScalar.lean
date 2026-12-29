module

public import Plaquette.Nut
import Mathlib.Tactic.Abel

/-! The spin algebra of hopping, density and onsite interaction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Nut

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {v : X → Bool → I} {H G : Op I}

namespace Scalar

theorem add (hh : Scalar v H) (hg : Scalar v G) : Scalar v (H+G) :=
  fun b => (hh b).add_right (hg b)

theorem sub (hh : Scalar v H) (hg : Scalar v G) : Scalar v (H-G) :=
  fun b => (hh b).sub_right (hg b)

theorem scale (hh : Scalar v H) (a : ℝ) : Scalar v (a • H) :=
  fun b => (hh b).smul_right _

theorem sum {J : Type} {s : Finset J} {f : J → Op I}
    (h : ∀ i ∈ s, Scalar v (f i)) : Scalar v (∑ i ∈ s, f i) :=
  fun b => Commute.sum_right _ _ _ (fun i hi => h i hi b)

theorem paired (hv : Separate v) (x y : X) :
    Scalar v (hop order (v x false) (v y false) + hop order (v x true) (v y true)) := by
  intro b
  apply sub_eq_zero.mp
  rw [mul_add,add_mul,add_sub_add_comm,← bracket,← bracket,transfer hv,transfer hv]
  cases b <;> simp

theorem bond (hv : Separate v) (x y : X) :
    Scalar v (corrHop (v x false) (v y false) + corrHop (v x true) (v y true)) := by
  rw [corrHop,corrHop,add_add_add_comm]
  exact (paired hv x y).add (paired hv y x)

theorem two (hv : Separate v) (x y : X) (u : ℝ) :
    Scalar v (∑ b, u • corrHop (v x b) (v y b)) := by
  rw [Fintype.sum_bool,add_comm,← smul_add]
  exact (bond hv x y).scale _

theorem density (hv : Separate v) (x : X) :
    Scalar v (number (v x false) + number (v x true)) := by
  simpa only [hop,occupancy] using paired hv x x

theorem repulsion (hv : Separate v) (x : X) :
    Scalar v (hub (v x false) (v x true)) := by
  let B := number (v x false) + number (v x true)
  have hidem (i : I) : number i * number i = number i := by
    rw [number,diagonal_mul_diagonal]
    congr 1
    ext s
    split <;> simp
  have commute (i j : I) : number i * number j = number j * number i := by
    simp only [number,diagonal_mul_diagonal,mul_comm]
  have he : hub (v x false) (v x true) = B + B - B * B := by
    simp only [hub,B,mul_add,add_mul,hidem,commute (v x true) (v x false),two_smul]
    abel
  have h := density hv x
  rw [he]
  exact (h.add h).sub (fun b => (h b).mul_right (h b))

end Scalar

end Nut
end Plaquette
