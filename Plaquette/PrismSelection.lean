module

public import Plaquette.PrismLeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Local matrix elements of any of the five spectral weights. Exact selection by charge and spin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def formW (W : Op Orb) (z v : Vec) := z ⬝ᵥ (W *ᵥ v) / 2
def entry (x y : Vec) (W : Op Orb) (a c j b f d k t : Bool) :=
  formW W (leg x y a c j b) (leg x y f d k t)

variable {W : Op Orb}

theorem pull_form (s : Turn) (hw : s.push W = W)
    (A B : Op Orb) (v z : Vec) :
    formW W (s.push A *ᵥ v) (s.push B *ᵥ z) =
    formW W (A *ᵥ s.pull v) (B *ᵥ s.pull z) := by
  have l := s.pull_dot (s.push A *ᵥ v) (s.push W *ᵥ (s.push B *ᵥ z))
  rw [s.pull_act,s.pull_act,s.pull_act,hw] at l
  exact congrArg (· / 2) l.symm

theorem scale_form (r q : ℝ) (z v : Vec) :
    formW W (r • z) (q • v) = r*q * formW W z v := by
  rw [formW,formW,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem vanish {r s : ℝ} {v z t : Vec}
    (w : W * diagonal t = diagonal t * W) (q : diagonal t *ᵥ z = r • z)
    (l : diagonal t *ᵥ v = s • v) (d : r ≠ s) : formW W z v = 0 := by
  have o : diagonal t *ᵥ (W *ᵥ v) = s • (W *ᵥ v) := by
    rw [mulVec_mulVec,← w,← mulVec_mulVec,l,mulVec_smul]
  rw [formW,disjoint q o d,zero_div]

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    (w : FunctionOf (energy (h U d μ t α) E) W)

include u w
variable (a c j b f q k z : Bool)

omit u in
theorem entry_swap (x y : Vec) :
    entry x y W a c j b f q k z = entry x y W f q k z a c j b := by
  rw [entry,entry,formW,formW,symm_dot w.symm,dotProduct_comm]

theorem charge_zero (e : numberAt a c ≠ numberAt f q) :
    entry x y W a c j b f q k z = 0 :=
  vanish (W_keeps (total_shift U d μ t α) w) (leg_all u a c j b) (leg_all u f q k z) e

theorem spin_zero (e : upAt a c b ≠ upAt f q z) :
    entry x y W a c j b f q k z = 0 :=
  vanish (W_keeps (spin_shift false U d μ t α) w) (leg_up u a c j b) (leg_up u f q k z) e

theorem both_spin :
    entry x y W a c j (!b) f q k (!z) = ε a * ε f * entry x y W a c j b f q k z := by
  obtain ⟨r,hr,m⟩ := spin_line u
  simp only [entry,leg,←ladder_spin]
  rw [pull_form spin (W_fixes spin (spin_H ..) w),m,m,
    mulVec_smul,mulVec_smul,scale_form,mul_mul_mul_comm r,hr,one_mul]

theorem by_reflection :
    ε (!j) * ε (!k) * entry x y W a c j b f q k z =
    ε a * ε f * entry x y W a c j b f q k z := by
  obtain ⟨r,hr,m⟩ := ref_line u
  have g := pull_form reflectA (W_fixes reflectA (reflect_H ..) w)
    (ladder c j b) (ladder q k z) (low x y a) (low x y f)
  rw [ladder_ref,ladder_ref,smul_mulVec,smul_mulVec,m,m,mulVec_smul,mulVec_smul,
    scale_form,scale_form,mul_mul_mul_comm r,hr,one_mul] at g
  exact g

theorem reflection_zero (e : ε (!j) * ε (!k) ≠ ε a * ε f) :
    entry x y W a c j b f q k z = 0 :=
  of_not_not fun n => e (mul_right_cancel₀ n (by_reflection u w a c j b f q k z))

theorem hole_eq :
    entry x y W true c j b true q k z = entry x y W false (!c) (!j) b false (!q) (!k) z := by
  obtain ⟨r,hr,m⟩ := ph_line u true
  have g := pull_form particleHole (W_fixes particleHole (ph ..) w)
    (ladder (!c) (!j) b) (ladder (!q) (!k) z) (low x y true) (low x y true)
  simp only [ladder_ph,Bool.not_not,m,mulVec_smul,scale_form,hr,one_mul] at g
  exact g

end Prism

end Seven
end Plaquette
