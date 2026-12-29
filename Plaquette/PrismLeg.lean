module

public import Plaquette.PrismCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Spin-resolved intermediate charges of all the odd-orbital excitations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def ladder (c j b : Bool) := if c then F j b else (F j b)ᵀ
def leg (x y : Vec) (a c j b : Bool) := ladder c j b *ᵥ low x y a
def numberAt (a c : Bool) : ℝ := mass a + ε (!c)
def upAt (a c b : Bool) : ℝ := half a + (if b then 0 else ε (!c))

theorem ladder_up (c j b : Bool) :
    Shift (nSpin false) (ladder c j b) (if b then 0 else ε (!c)) := by
  have g := raise_shift j b false
  cases c
  · cases b <;> simpa [ladder,ε] using g.transpose
  · cases b <;> simpa [ladder,ε] using g

theorem ladder_all (c j b : Bool) : Shift total (ladder c j b) (ε (!c)) := by
  have g : Shift total (F j b) 1 := by
    intro i k e
    rw [total_eq,total_eq]
    have t := raise_shift j b false i k e
    have u := raise_shift j b true i k e
    cases b <;> norm_num at t u <;> linarith only [t,u]
  cases c
  · exact g.transpose
  · exact g

theorem ladder_spin (c j b : Bool) : spin.push (ladder c j b) = ladder c j (!b) := by
  cases c <;> simp [ladder,Signed.push_transpose,spin_F]

theorem ladder_ref (c j b : Bool) :
    reflectA.push (ladder c j b) = ε (!j) • ladder c j b := by
  cases c <;> simp [ladder,Signed.push_transpose,reflect_F,transpose_smul]

theorem ladder_ph (c j b : Bool) :
    particleHole.push (ladder c j b) = ladder (!c) (!j) b := by
  cases c <;> simp [ladder,Signed.push_transpose,ph_F]

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    {W : Op Orb} (w : FunctionOf (energy (h U d μ t α) E) W)
include u

theorem leg_all (a c j b : Bool) :
    diagonal total *ᵥ leg x y a c j b = numberAt a c • leg x y a c j b :=
  at_level (ladder_all c j b) (ground u a).charge

theorem leg_up (a c j b : Bool) :
    diagonal (nSpin false) *ᵥ leg x y a c j b = upAt a c b • leg x y a c j b :=
  at_level (ladder_up c j b) (population u a false)

theorem leg_odd (a c j b f : Bool) : low x y f ⬝ᵥ leg x y a c j b = 0 :=
  charge_orth (ground u f).charge (leg_all u a c j b)
    (by cases a <;> cases c <;> cases f <;> norm_num [numberAt,mass,ε])

omit u in
theorem W_fixes (s : Turn) (q : s.push (h U d μ t α) = h U d μ t α)
    (w : FunctionOf (energy (h U d μ t α) E) W) : s.push W = W :=
  w.fixed s (by rw [energy,map_sub,map_smul,map_one,q])

omit u in
theorem W_keeps {v : Vec} (l : Shift v (h U d μ t α) 0)
    (w : FunctionOf (energy (h U d μ t α) E) W) : W * diagonal v = diagonal v * W :=
  w.commute _ (by rw [energy,sub_mul,mul_sub,keep l,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul])

end Prism

end Seven
end Plaquette
