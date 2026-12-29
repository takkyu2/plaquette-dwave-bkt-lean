module

public import Plaquette.BankJet
public import Plaquette.RigTrace
public import Plaquette.RushDiagonal
public import Plaquette.BrookSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identify the two winding seams as real fields in the full charge estimate. -/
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

def seamArg (s : AnglesR) (e : Bond n) := s e.2/2 * (cross e.2 (e,false):ℝ)

theorem seam_value (e : Bond n) :
    traceField (inR s) e = angle (seamArg s e) := by
  unfold traceField inR seamArg angle seam
  rw [Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem field_value :
    view (Mode n P) (Charge.field c β (seamArg s : Bond n → ℝ)) =
      matrix c β (traceField (inR s) : LinkField n) none := by
  have he : Charge.field c β (seamArg s : Bond n → ℝ) =
      gen ((-β) • (∑ x : Site n, onsite c x)) (fun e => (-β) • transfer c e)
        1 (traceField (inR s)) := by
    simp only [Charge.field,gen,Pi.one_apply,one_mul,seam_value,angle,Charge.phase,
      Complex.ofReal_neg,neg_mul,transpose_smul,Charge.lift_scale,liftR_sum,
      smul_add,Finset.smul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  rw [he,view_gen]
  rfl

theorem field_unit :
    Charge.massT (Charge.field c β (seamArg s : Bond n → ℝ)) =
      (twin c none β (1:RealOp P n none) (traceField (inR s))).re := by
  have hi := Charge.massT_eq (Charge.field_herm c β (seamArg s : Bond n → ℝ))
  rw [hi,twin,linkTrace,liftR_one,mul_one,← matrix,← field_value,← view_exp,view_trace,
    Matrix.trace,Complex.re_sum]
  simp only [diag_apply,Charge.diagonal_eq (Charge.field_herm c β (seamArg s : Bond n → ℝ)),Complex.ofReal_re]

end Bank
end Plaquette
