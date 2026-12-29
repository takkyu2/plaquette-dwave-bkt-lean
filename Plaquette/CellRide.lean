module

public import Plaquette.CellDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A time history on the whole cell and its exact restriction to the spin block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {A : Sq ι} {X Y B C P Q H K : Sq κ} {a b c δ t u s : ℝ}

structure Ride (E : Corner ι κ) (H : Sq ι) (c t : ℝ) (X : Sq κ) (A : Sq ι) : Prop where
  inside : X*E.P = E.op A
  stable : Commute X E.P
  rest : ‖X*(1-E.P)‖ ≤ Real.exp (c*t)
  low : Path H t A

namespace Ride
variable {E : Corner ι κ} {V W D : Sq ι}

theorem cat (h : Ride E D c s X V) (k : Ride E D c t Y W) :
    Ride E D c (s+t) (X*Y) (V*W) := by
  refine ⟨?_,h.stable.mul_left k.stable,?_,h.low.cat k.low⟩
  · rw [Matrix.mul_assoc,k.inside,E.inside h.inside]
  have he : Commute Y (1-E.P) := (Commute.one_right _).sub_right k.stable
  have hh := product_le h.rest k.rest
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (1-E.P),← he.eq,Matrix.mul_assoc Y,
    E.proj.compl.idem,← Matrix.mul_assoc,← Real.exp_add,← mul_add] at hh
  exact hh

theorem free (hx : X.IsSymm) (h : X*E.P = E.op D)
    (hu : ∀ μ, Law μ → μ (X + b • (1-E.P)) ≤ a) (ht : 0 ≤ t) :
    Ride E D (a-b) t (waitFor X t) (waitFor D t) := by
  have hc := E.commute h hx
  exact ⟨E.wait h t,(hc.smul_left t).exp_left,
    free_bound X _ E.proj.compl ((Commute.one_right _).sub_right hc) hu ht,
    .free ht⟩

theorem mark (ha : ‖A‖ ≤ 1) : Ride E D c 0 (E.op A) A := by
  refine ⟨E.right _,(E.right _).trans (E.left _).symm,?_,.mark ha⟩
  rw [mul_sub,mul_one,E.right,sub_self,norm_zero]
  exact (Real.exp_pos _).le

theorem start [Nonempty ι] (E : Corner ι κ) (D : Sq ι) (c : ℝ) : Ride E D c 0 1 1 := by
  refine ⟨by rw [one_mul];rfl,Commute.one_left _,?_,.mark (by simp)⟩
  rw [one_mul,mul_zero,Real.exp_zero]
  exact short E.proj.compl

theorem capped [Nonempty ι] [Nonempty κ] (h : Ride E D c 1 X A)
    (hd : D.IsSymm) (he : E.P.trace = Fintype.card ι)
    (hb : E.P * B * E.P = E.op V) (hu : ‖B‖ ≤ a) (hv : ‖V‖ ≤ a) :
    |(X*B).trace| ≤ ((exp D).trace + Fintype.card κ * Real.exp c) * a := by
  have hh := trace_remainder E he h.inside hb h.rest hu
  have ht := Path.offer hd h.low rfl hv
  rw [trace_mul_comm] at ht
  rw [mul_one] at hh
  have hm := abs_sub_le (X*B).trace (A*V).trace 0
  rw [sub_zero,sub_zero] at hm
  exact hm.trans ((add_le_add hh ht).trans_eq (by ring))

end Ride

end Cellar
end Plaquette
