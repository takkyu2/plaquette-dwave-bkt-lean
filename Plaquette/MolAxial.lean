module

public import Plaquette.MolTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Control of longitudinal and transverse group averages for the two-orientation molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable (J) [Nonempty J]

theorem Range.axis (h : Range t q w r γ) (c : Bool) :
    rms (measure J t q γ) (group J c axial - γ • (1:Double J)) ≤ width (pop J) := by
  have hs := (h.tight J).sum
  have hd := (h.tight J).diff
  have hl := legal J t q γ
  cases c
  · rw [show group J false axial - γ • (1:Double J) =
        (1/2:ℝ) • (axSum J γ + axDiff J) by unfold axSum axDiff;module,
      rms_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [hs,hd,rms_add hl (axSum J γ) (axDiff J)]
  rw [show group J true axial - γ • (1:Double J) =
      (1/2:ℝ) • (axSum J γ - axDiff J) by unfold axSum axDiff;module,
    rms_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [hs,hd,rms_minus hl (axSum J γ) (axDiff J)]

theorem Range.ladder (h : Range t q w r γ) (c d : Bool) :
    rms (measure J t q γ) (group J c (Crown.ladder d) - key J d) ≤ width (pop J) := by
  cases c
  · simp only [key,sub_self,rms,square,transpose_zero,mul_zero,map_zero,Real.sqrt_zero]
    exact width_nn _
  rw [key,← neg_sub,← neg_one_smul ℝ,rms_scale,abs_neg,abs_one,one_mul]
  cases d
  · have ha := (h.tight J).reverse
    rw [liftDiff,transpose_sub,group_tr,group_tr,up_tr] at ha
    exact ha
  exact (h.tight J).lift

theorem Range.vertical (h : Range t q w r γ) (c : Bool) :
    rms (measure J t q γ) (group J c axial * group J c axial - (γ^2) • (1:Double J))
      ≤ 2*width (pop J) := by
  let Z := group J c axial
  have he : Z*Z - (γ^2) • (1:Double J) =
      (Z + γ • (1:Double J)) * (Z - γ • (1:Double J)) := by
    simp only [add_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,sq]
    module
  rw [he]
  have hb : ‖Z + γ • (1:Double J)‖ ≤ 2 := by
    refine (plus_cap (simple_axis J c).norm (le_refl ‖γ • (1:Double J)‖)).trans ?_
    rw [norm_smul,Real.norm_eq_abs,norm_one]; linarith [h.inside]
  exact (rms_left (legal ..) ..).trans (mul_le_mul hb (h.axis J c) (rms_nn ..) (by norm_num))

end Twins
end Crown
end Plaquette
