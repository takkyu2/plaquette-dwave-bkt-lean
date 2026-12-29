module

public import Plaquette.CrownAxial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control of an opposite-charge pair without commuting past the density matrix. -/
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
omit [Nonempty J] in
theorem key_average (d : Bool) :
    (1/2:ℝ) • (key J d * key J (!d) + key J (!d) * key J d) =
      modelLength J false - group J false axial * group J false axial := by
  rw [← length_correct,cas,group_tr,up_tr,add_sub_cancel_right]
  cases d
  · rfl
  simp [key,ladder,add_comm]

theorem Setting.pair (h : Setting t q w r γ) (d : Bool) :
    rms (law J t q γ) (key J d * key J (!d) - (r^2) • (1:Double J)) ≤
      3 * delay (pop J) := by
  have he : key J d * key J (!d) - (r^2) • (1:Double J) =
      away J false w - (group J false axial*group J false axial -
        (γ^2) • (1:Double J)) + (1/2:ℝ) • lie (key J d) (key J (!d)) := by
    have hh := key_average J d
    rw [away,← h.circle,lie]
    rw [show modelLength J false = _ from (eq_sub_iff_add_eq.mp hh).symm]
    module
  have hl := law_ok J t q γ
  rw [he]
  refine (rms_add hl ..).trans ((add_le_add
    ((rms_minus hl ..).trans (add_le_add ((h.tight J).both _) (h.vertical J false)))
    (le_refl _)).trans ?_)
  rw [rms_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have ht := (rms_bound hl _).trans ((key_simple J d).comm (key_simple J (!d)))
  unfold delay
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,inv_pos.mpr (pop_pos J)]

theorem Setting.cancel (h : Setting t q w r γ) (c d : Bool) :
    rms (law J t q γ) (key J (!d) * group J c (Crown.ladder d) - (r^2) • (1:Double J)) ≤
      4 * delay (pop J) := by
  have hl := law_ok J t q γ
  have ht := h.pair J (!d)
  rw [Bool.not_not] at ht
  have hv := (rms_left hl ..).trans (mul_le_mul (key_simple J (!d)).norm
    (h.ladder J c d) (rms_nn ..) zero_le_one)
  have he := (rms_add hl ..).trans (add_le_add hv ht)
  rw [mul_sub,sub_add_sub_cancel] at he
  refine he.trans ?_
  unfold delay
  linarith [one_div_pos.mpr (pop_pos J)]

end Crown
end Plaquette
