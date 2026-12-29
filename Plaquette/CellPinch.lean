module

public import Plaquette.CellTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A one-sided Gibbs comparison based solely on compression. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {A : Sq ι} {X Y B C P Q H K : Sq κ} {a b c δ t u s : ℝ}

theorem split_trace (hp : Projection P) (h : Commute P X) (Y : Sq κ) :
    (X*Y).trace = (X*(P*Y*P)).trace + (X*((1-P)*Y*(1-P))).trace := by
  have hh (Q : Sq κ) (hq : Projection Q) (hc : Commute Q X) :
      (X*(Q*Y*Q)).trace = (X*(Q*Y)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc Q,hq.idem]
  rw [hh P hp h,hh _ hp.compl ((Commute.one_left _).sub_left h),sub_mul,one_mul,mul_sub,
    trace_sub,add_sub_cancel]

theorem mix_sym (hx : X.IsSymm) (hp : Projection P) : (P*X*P).IsSymm := by
  rw [IsSymm,transpose_mul,transpose_mul,hx.eq,hp.symm.eq,Matrix.mul_assoc]

namespace Corner

variable (E : Corner ι κ)

def trial (A : Sq ι) (X : Sq κ) := E.op A + (1-E.P)*X*(1-E.P)

theorem trial_sym (ha : A.IsSymm) (hx : X.IsSymm) : (E.trial A X).IsSymm :=
  IsSymm.add (by rw [IsSymm,← E.tr,ha.eq]) (mix_sym hx E.proj.compl)

theorem trial_cut (A : Sq ι) (X : Sq κ) : E.trial A X * E.P = E.op A := by
  rw [trial,add_mul,E.right,Matrix.mul_assoc _ (1-E.P) E.P,sub_mul _ _ E.P,one_mul,E.proj.idem,
    sub_self,mul_zero,add_zero]

theorem trial_test (ha : A.IsSymm) (hx : X.IsSymm) :
    Gibbs.avg (E.trial A X) (E.trial A X - X) =
      Gibbs.avg (E.trial A X) (E.op A - E.P*X*E.P) := by
  have hc := (E.commute (E.trial_cut A X) (E.trial_sym ha hx)).symm.exp_right
  rw [map_sub,map_sub]
  have hh : Gibbs.avg (E.trial A X) X = Gibbs.avg (E.trial A X) (E.P*X*E.P) +
      Gibbs.avg (E.trial A X) ((1-E.P)*X*(1-E.P)) := by
    simp only [Gibbs.avg,LinearMap.coe_mk,AddHom.coe_mk]
    rw [split_trace E.proj hc,add_div]
  rw [hh]
  conv => lhs; lhs; arg 2; rw [trial]
  rw [map_add]
  ring


theorem compare [Nonempty ι] [Nonempty κ]
    (hh : E.P.trace = Fintype.card ι) (ha : A.IsSymm) (hx : X.IsSymm)
    (he : ‖E.op A - E.P*X*E.P‖ ≤ δ) :
    (exp A).trace ≤ Real.exp δ * (exp X).trace := by
  have hs := E.trial_sym ha hx
  have hl := gibbs_law hs
  have he' : Gibbs.avg (E.trial A X) (E.trial A X - X) ≤ δ := by
    rw [E.trial_test ha hx]
    exact (le_abs_self _).trans ((hl.bound _).trans he)
  refine le_trans ?_ (Gibbs.endpoint hs hx he')
  have hp := hl.square (1-E.P)
  rw [E.proj.compl.square,map_sub,hl.one] at hp
  have hb := (div_le_iff₀ (exp_trace_pos hs)).mp (sub_nonneg.mp hp)
  rwa [E.transport (E.trial_cut A X),E.preserves hh,one_mul] at hb

end Corner

end Cellar
end Plaquette
