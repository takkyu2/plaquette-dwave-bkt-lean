module

public import Plaquette.CrownNote
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The vertical component and each transverse difference concentrate in the right thermal seminorm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

variable (J) [Nonempty J]

theorem Setting.axis (h : Setting t q w r γ) (c : Bool) :
    rms (law J t q γ) (group J c axial - γ • (1:Double J)) ≤ width (pop J) := by
  have hs := (h.tight J).sum
  have hd := (h.tight J).diff
  have hl := law_ok J t q γ
  cases c
  · rw [show group J false axial - γ • (1:Double J) =
        (1/2:ℝ) • (axSum J γ + axDiff J) by unfold axSum axDiff;module,
      rms_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [hs,hd,rms_add hl (axSum J γ) (axDiff J)]
  rw [show group J true axial - γ • (1:Double J) =
      (1/2:ℝ) • (axSum J γ - axDiff J) by unfold axSum axDiff;module,
    rms_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [hs,hd,rms_minus hl (axSum J γ) (axDiff J)]

theorem Setting.ladder (h : Setting t q w r γ) (c d : Bool) :
    rms (law J t q γ) (group J c (Crown.ladder d) - key J d) ≤ width (pop J) := by
  cases c
  · simp only [key,sub_self,rms,square,transpose_zero,mul_zero,map_zero,Real.sqrt_zero]
    exact width_nn _
  rw [key,← neg_sub,← neg_one_smul ℝ,rms_scale,abs_neg,abs_one,one_mul]
  cases d
  · have ha := (h.tight J).reverse
    rw [liftDiff,transpose_sub,group_tr,group_tr,up_tr] at ha
    exact ha
  exact (h.tight J).lift

theorem Setting.vertical (h : Setting t q w r γ) (c : Bool) :
    rms (law J t q γ) (group J c axial * group J c axial - (γ^2) • (1:Double J))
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
  exact (rms_left (law_ok ..) ..).trans (mul_le_mul hb (h.axis J c) (rms_nn ..) (by norm_num))

end Crown
end Plaquette
