module

public import Plaquette.RiserMass
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A smeared raising or lowering direction and transfer of its extensive sum between adjacent counts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

def flow (H : CM κ) (E : ι × Bool → CM κ) (K : ℝ) (s : Bool) :=
  ∑ i, (E (i,s))ᴴ * rear K H E (i,s)

variable [Nonempty κ] (h : Fast H E K)
include h

theorem shift (i : ι × Bool) : exp H * front K H E i = rear K H E i * exp H :=
  bridge h.herm (width_pos h.nn) _

theorem flow_eq (hp : Gate H P) (hq : Gate H Q) (hc : ∀ i, E (i,s)*P = Q*E (i,s)) :
    flow H E K s * (exp H * P) =
      ∑ i, (E (i,s))ᴴ * (exp H * Q) * front K H E (i,s) := by
  rw [flow,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have he : front K H E (i,s) * P = Q * front K H E (i,s) :=
    hp.smooth hq h.herm (hc i) _ _
  rw [Matrix.mul_assoc _ _ (exp H * P),← Matrix.mul_assoc (rear K H E (i,s)),← shift h,
    Matrix.mul_assoc (exp H),he]
  simp only [Matrix.mul_assoc]

theorem shift_trace (hp : Gate H P) (hq : Gate H Q) (hc : ∀ i, E (i,s)*P = Q*E (i,s))
    (X : CM κ) :
    observe H P (X * flow H E K s) =
      ∑ i, observe H Q (front K H E (i,s) * X * (E (i,s))ᴴ) := by
  rw [obs,eval_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,flow_eq h hp hq hc,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [obs,eval_eq,Matrix.mul_assoc _ _ X,Matrix.mul_assoc (E (i,s))ᴴ,trace_mul_comm (E (i,s))ᴴ]
  simp only [Matrix.mul_assoc]

omit h [Nonempty κ] in
theorem Gate.flip (hp : Gate H P) (hh : H.IsHermitian) (X : CM κ) :
    observe H P Xᴴ = star (observe H P X) := by
  rw [obs,obs,hp.slide Xᴴ,← adj_eval hh,conjTranspose_mul,hp.herm]

end Ladder
end Charge
end Plaquette
