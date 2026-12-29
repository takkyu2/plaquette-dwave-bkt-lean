module

public import Plaquette.CrownRate
public import Plaquette.CrownCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform thermal bound for the velocity of a spin mean. -/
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

variable [Nonempty J] {U : Double J}

omit [Nonempty J] in
theorem Simple.twice (h : Simple U) : Blend J U 2 := by
  obtain ⟨b,A,ha,rfl⟩ := h
  exact .groupAt _ _ _ (by linarith)

theorem advance_duo (h : Setting t q w r γ) (hx : Simple U) :
    Rate (law J t q γ) (delay (pop J))
      (spinLie (pop J) U (square (liftDiff J) + square (liftDiff J)ᵀ)) 72 := by
  have hl := law_ok J t q γ
  have hu : Blend J (liftDiff J) 3 := by
    simpa only [show (2:ℝ)+1=3 by norm_num,liftDiff] using
      Blend.minus (simple_up J false).twice (simple_up J true).blend
  have ht := h.tight J
  rw [spinLie,lie_add,smul_add]
  exact (Rate.plus hl (advance_square hl hx hu ht.lift ht.reverse)
    (advance_square hl hx hu.tr ht.reverse (by rw [transpose_transpose];exact ht.lift))).mono
    (by norm_num) (delay_nn J)

theorem advance_sum (h : Setting t q w r γ) (hx : Simple U) :
    Rate (law J t q γ) (delay (pop J)) (spinLie (pop J) U (square (axSum J γ))) 36 := by
  have ha : Blend J ((2*γ) • (1:Double J)) 1 := by
    refine Simple.blend ⟨false, (2*γ) • (1:Sq Bool),?_,?_⟩
    · rw [norm_smul,norm_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [h.inside]
    rw [group_scale,group,mean_one,map_one]
  have hu : Blend J (axSum J γ) 3 := by
    simpa only [show (1:ℝ)+1+1=3 by norm_num,axSum] using
      Blend.minus ((simple_axis J false).blend.plus (simple_axis J true).blend) ha
  refine advance_square (law_ok ..) hx hu (h.tight J).sum ?_
  rw [axSum,transpose_sub,transpose_add,group_tr,group_tr,axial_tr,transpose_smul,transpose_one]
  exact (h.tight J).sum

theorem advance_diff (h : Setting t q w r γ) (hx : Simple U) :
    Rate (law J t q γ) (delay (pop J)) (spinLie (pop J) U (square (axDiff J))) 36 := by
  have hu : Blend J (axDiff J) 3 := by
    simpa only [show (2:ℝ)+1=3 by norm_num,axDiff] using
      Blend.minus (simple_axis J false).twice (simple_axis J true).blend
  refine advance_square (law_ok ..) hx hu (h.tight J).diff ?_
  rw [axDiff,transpose_sub,group_tr,group_tr,axial_tr]
  exact (h.tight J).diff

omit [DecidableEq κ] in
theorem spin_plus (m : ℝ) (A B C : Sq κ) :
    spinLie m A (B+C) = spinLie m A B + spinLie m A C := by
  rw [spinLie,lie_add,smul_add];rfl

omit [DecidableEq κ] in
theorem spin_scale (m : ℝ) (A B : Sq κ) (x : ℝ) :
    spinLie m A (x • B) = x • spinLie m A B := by rw [spinLie,lie_smul,smul_comm];rfl


def velocity : ℝ := 100000

theorem Setting.slow (h : Setting t q w r γ) (hx : Simple U) :
    Rate (law J t q γ) (delay (pop J)) (lie (engine J t q γ) U) velocity := by
  have hl := law_ok J t q γ
  have ht := h.high
  have hu := h.cap
  have hp := h.pos
  have hz := h.easy
  have ha := (advance_duo h hx).scale (show |t/4| ≤ 400 by rw [abs_le];constructor <;> linarith)
  have hb := (advance_sum h hx).scale (show |(t+q)/4| ≤ 400 by rw [abs_le];constructor <;> linarith)
  have hc := (advance_diff h hx).scale (show |(t-q)/4| ≤ 400 by rw [abs_le];constructor <;> linarith)
  rw [hx.swap,extra,penalty,spin_plus,spin_plus,spin_scale,spin_scale,spin_scale]
  exact (Rate.plus hl (Rate.plus hl ha hb) hc).mono (by norm_num [velocity]) (delay_nn J)

theorem shrink_delay : Tendsto delay atTop (𝓝 0) := by
  unfold delay
  simpa only [one_div,add_zero] using shrink_width.add (tendsto_inv_atTop_zero (𝕜:=ℝ))

end Crown
end Plaquette
