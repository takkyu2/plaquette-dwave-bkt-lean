module

public import Plaquette.GleamCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Local orbital differences carry precisely one electronic charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.LightGauge
open Crystal Tensor Matrix NormedSpace
open scoped Plaquette.Seven
open Gleam (ramp)
open Crystal.Flow (length)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
variable {n d : ℕ} {g β ξ ζ : ℝ}

variable (f : Grid n d → ℝ)
def signed (q : Bool) (x : ℝ) := if q then -x else x

theorem op_shift (u : Index n d) (o : Orb) (q : Bool) :
    Shift (charge (value f)) (Spec.Dimer.op u q o) (signed q (f u.1)) := by
  have hx := create_shift order (value f) (u,o)
  cases q
  · exact hx
  exact hx.transpose

theorem port_shift (u : Index n d) (k : Port) (q : Bool) :
    Shift (charge (value f)) (port u k q) (signed q (f u.1)) := by
  rw [Direct.port_at]
  cases k
  · exact (op_shift _ _ _ _).sub (op_shift _ _ _ _)
  exact op_shift _ _ _ _

theorem bridge (x : Grid n d) (i j : Bool) (k : Port) :
    Shift (charge (value f)) (Dimer.crossing (x,i) (x,j) k) 0 := by
  have h₁ := (port_shift f (x,i) k true).mul (port_shift f (x,j) k false)
  have h₂ := (port_shift f (x,i) k false).mul (port_shift f (x,j) k true)
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,neg_add_cancel,add_neg_cancel] at h₁ h₂
  exact h₁.sub h₂

theorem carry (i : Fin n) (x : Grid n d) (g ξ ζ : ℝ) :
    Shift (charge (value f)) (forward i x g ξ ζ) (f (Crystal.step i x)-f x) := by
  refine Shift.smul (Shift.sum fun j _ => Shift.sum fun l _ =>
    Shift.smul (Shift.sum fun k _ => Shift.smul ?_ _) _) _
  rw [sub_eq_add_neg]
  exact (port_shift f (Crystal.step i x,j) k false).mul (port_shift f (x,l) k true)

def interior (S : Solid n) (d : ℕ) (g : ℝ) :=
  -(h0 n d S.l.U S.l.d S.l.μ S.l.t S.l.α + g • ∑ x : Grid n d, Dimer.hop S.r S.ξ S.ζ (.inl x))

theorem still (S : Solid n) (g : ℝ) : Shift (charge (value f)) (interior S d g) 0 := by
  apply Shift.neg
  refine Shift.add (Shift.sum fun u _ => ?_) (Shift.smul (Shift.sum fun x _ => ?_) _)
  · rw [Direct.core_at]
    exact core_free _ _ _ _ _ _ _
  exact Shift.smul (Shift.smul (Shift.sum fun k _ => Shift.smul (bridge f x false true k) _) _) _

end Mol.Dimer.LightGauge
end Plaquette
