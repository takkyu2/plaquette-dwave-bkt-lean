module

public import Plaquette.MeanPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Polarization of the discrete thermal loss without assuming equal-time commutativity. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


theorem parallelogram (H : Sq κ) (β : ℝ) (N : ℕ) (X Y : Sq κ) :
    timePair H β N (X+Y) (X+Y) + timePair H β N (X-Y) (X-Y) =
      2*timePair H β N X X + 2*timePair H β N Y Y := by
  simp only [timePair,timeMean,pair,mul_add,add_mul,mul_sub,sub_mul,trace_add,
    trace_sub,add_div,sub_div,sum_add_distrib,sum_sub_distrib]
  ring

variable [Nonempty κ] {H X Y : Sq κ} {β : ℝ} {N : ℕ}

theorem cross_floor (h : H.IsSymm) (hN : 0 < N) (hb : 80*N ≤ β)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    2*timePair H β N X X - state H β (X*X) + (2*timePair H β N Y Y - state H β (Y*Y))
      - timePair H β N (X-Y) (X-Y) ≤ 2*state H β (X*Y) := by
  have ha := (law h β).swap X Y
  rw [hx,hy] at ha
  have hh := mean_max h hN hb (show (X+Y)ᵀ = X+Y by rw [transpose_add,hx,hy])
  simp only [add_mul,mul_add,map_add,← ha] at hh
  linarith only [hh,parallelogram H β N X Y]

end Time

end Lattice
end Plaquette
