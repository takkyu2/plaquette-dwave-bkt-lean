module

public import Plaquette.CrownBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quadratic losses have bounded velocity and vanishing thermal velocity. -/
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

structure Rate (μ : Sq κ →ₗ[ℝ] ℝ) (ε : ℝ) (B : Sq κ) (a : ℝ) : Prop where
  op : ‖B‖ ≤ a
  th : rms μ B ≤ a * ε

namespace Rate

theorem plus (h : Law μ) (hx : Rate μ ε X a) (hy : Rate μ ε Y b) :
    Rate μ ε (X+Y) (a+b) :=
  ⟨plus_cap hx.op hy.op,
    (rms_add h ..).trans ((add_le_add hx.th hy.th).trans_eq (add_mul ..).symm)⟩

theorem scale (hx : Rate μ ε X a) (hy : |y| ≤ b) :
    Rate μ ε (y • X) (b*a) := by
  refine ⟨?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hy hx.op (norm_nonneg _) ((abs_nonneg _).trans hy)
  rw [rms_scale,mul_assoc]
  exact mul_le_mul hy hx.th (rms_nn ..) ((abs_nonneg _).trans hy)

theorem mono (hx : Rate μ ε X a) (hab : a ≤ b) (he : 0 ≤ ε) :
    Rate μ ε X b :=
  ⟨hx.op.trans hab,hx.th.trans (mul_le_mul_of_nonneg_right hab he)⟩

end Rate

def delay (m : ℝ) := width m + 1/m

variable [Nonempty J] {X U Y : Double J} {ν : Double J →ₗ[ℝ] ℝ}

omit [DecidableEq J] in
theorem delay_nn (J : Type) [Nonempty J] [Fintype J] : 0 ≤ delay (pop J) :=
  add_nonneg (width_nn _) (div_nonneg zero_le_one (pop_pos J).le)

theorem rms_interchange (h : Law ν) (hu : Blend J U a) (hv : Blend J Y b) :
    rms ν (U*Y) ≤ b*rms ν U + 2*a*b/pop J := by
  refine le_trans ?_ (add_le_add
    ((rms_left h Y U).trans (mul_le_mul_of_nonneg_right hv.norm (rms_nn ..)))
    ((rms_bound h _).trans (hu.small hv)))
  exact le_trans (le_of_eq (congrArg (rms ν)
    (show U*Y = Y*U + lie U Y by rw [lie,add_sub_cancel]))) (rms_add h ..)

theorem advance_square (h : Law ν) (hx : Simple X)
    (hu : Blend J U 3) (hs : rms ν U ≤ width (pop J)) (ht : rms ν Uᵀ ≤ width (pop J)) :
    Rate ν (delay (pop J)) (spinLie (pop J) X (square U)) 36 := by
  have ha := hx.blend.bracket hu.tr
  have hb := hx.blend.bracket hu
  rw [spinLie,square,lie_mul,smul_add,← Matrix.smul_mul,← Matrix.mul_smul]
  change Rate _ _ (spinLie (pop J) X Uᵀ * U + Uᵀ * spinLie (pop J) X U) _
  refine ⟨?_,?_⟩
  · exact (plus_cap (product_le ha.norm hu.norm) (product_le hu.tr.norm hb.norm)).trans
      (by norm_num)
  refine (rms_add h ..).trans ((add_le_add ((rms_left h ..).trans (mul_le_mul
    ha.norm hs (rms_nn ..) (by norm_num))) ((rms_interchange h hu.tr hb).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ht (by norm_num)) _))).trans ?_)
  unfold delay
  simp only [div_eq_mul_inv]
  linarith only [width_nn (pop J)]

end Crown
end Plaquette
