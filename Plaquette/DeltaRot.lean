module

public import Plaquette.DeltaField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Rotate the trace by the total number operator with no change of one-body basis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

open Track Cloud
open Flux hiding angle
set_option synthInstance.maxSize 4096
variable (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (w : Winding)
  (s : AnglesR) (t : ℝ)

def rotated (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (t : ℝ) (z : LinkField n) :=
  ∑ j ∈ counts (Mode n P), Complex.exp (angle t * j) *
    twin c (some j) β (block (some j) X) z

theorem paid_view :
    view ι (Charge.tag ι t) = diagonal fun i : Full ι => Complex.exp (angle t * count i) := by
  ext i j
  change (Charge.tag ι t) i.val j.val = _
  by_cases h : i=j
  · subst j
    rw [Charge.tag,diagonal_apply_eq,diagonal_apply_eq,Charge.phase,angle,count]
    push_cast
    congr 1;ring
  rw [Charge.tag,diagonal_apply_ne _ (mt Subtype.ext h),diagonal_apply_ne _ h]

theorem rotated_eq :
    rotated c β X t (traceField (inR s)) =
      Charge.observe (Charge.field c β (seamArg s)) (Charge.tag _ t) (liftR X) := by
  have h := conserved c β (traceField (inR s) : LinkField n)
  rw [Charge.obs,Charge.eval_eq,← view_trace,map_mul,map_mul,view_exp,field_value,paid_view,
    view_block,decompose_mul (fun j => Complex.exp (angle t * j)) _ _ h.heat,rotated]
  refine sum_congr rfl fun j _ => ?_
  rw [h.heat_at,at_sector]
  rfl

theorem rotated_laurent :
    Laurent (fun v => rotated c β X t (traceField (angles v)))
      (fun w => jet c β X false w (angle t)) := by
  intro v
  refine (hasSum_sum (s:=counts (Mode n P)) (fun j hj =>
    ((projected c (some j) β (charge_ok hj) (block (some j) X)) v).mul_left
      (Complex.exp (angle t * j)))).congr_fun fun w => ?_
  simp only [jet,value,piece_full,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end Bank
end Plaquette
