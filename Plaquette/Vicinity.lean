module

public import Plaquette.Locality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Only edges meeting the chosen support contribute to the rotation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable {G} {U : Finset I} {B : Sq κ}

theorem On.block (ha : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (G.T e) B ∧ Commute (G.P e) B ∧ Commute (G.A e) B := by
  rw [in_touch,not_or] at he
  have hl := ha _ he.1
  have hr := ha _ he.2
  refine ⟨?_,(hl _).mul_left (hr _),(hl _).add_left (hr _)⟩
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun _ _ =>
    ((hl _).mul_left (hr _)).sub_left ((hl _).mul_left (hr _))

theorem On.mixer (ha : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (G.X e) B := by
  obtain ⟨ht,hp,hk⟩ := ha.block he
  apply commute_range (G.A_sym e) _ hk
  · rw [G.AX]
    exact ht.mul_left hp
  · obtain ⟨Y,hY⟩ := mixer_range (G.p e) (G.q e) (G.apart e)
    exact ⟨G.sign e • Y,by rw [A,Matrix.mul_smul,hY]; rfl⟩

theorem On.commute (ha : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (G.S e) B := by
  have ht := commute_tr (ha.tr.mixer he)
  rw [transpose_transpose] at ht
  exact (ha.mixer he).sub_left ht

theorem On.local_sum (ha : G.On U B) :
    lie G.rotation B = ∑ e ∈ G.touch U, lie (G.S e) B := by
  rw [rotation,lie_first]
  exact (sum_subset (subset_univ _) fun i _ h => lie_eq_zero (ha.commute h)).symm

variable (G) (e : E)

theorem X_norm : ‖G.X e‖ ≤ 240 := by
  rw [X,norm_smul,Real.norm_eq_abs,sign_abs,one_mul]
  exact short_mixer _ _ (G.apart e)

theorem T_norm : ‖G.T e‖ ≤ 16 := by
  rw [T,norm_smul,Real.norm_eq_abs,sign_abs,one_mul]
  exact short_beam _ _ _ _

theorem S_norm : ‖G.S e‖ ≤ 480 :=
  (minus_cap (G.X_norm e) ((norm_tr _).le.trans (G.X_norm e))).trans (by norm_num)

theorem O_norm : ‖G.O e‖ ≤ 32 := by
  have hp := short (G.P_proj e)
  exact (plus_cap (product_le (G.T_norm e) hp)
    (product_le hp (G.T_norm e))).trans (by norm_num)

theorem Y_norm : ‖G.Y e‖ ≤ 32 := by
  have ho : ‖(1/2:ℝ) • G.O e‖ ≤ 16 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [G.O_norm e]
  exact (minus_cap (G.T_norm e) ho).trans (by norm_num)

theorem R_norm : ‖G.R e‖ ≤ 48 :=
  (minus_cap (G.T_norm e) (G.O_norm e)).trans (by norm_num)

theorem S_comm (B : Sq κ) : ‖lie (G.S e) B‖ ≤ 1000 * ‖B‖ := by
  exact (lie_norm _ _).trans (mul_le_mul_of_nonneg_right (by linarith [G.S_norm e]) (norm_nonneg _))

variable {G} [DecidableEq E]

theorem On.speed (ha : G.On U B) :
    ‖lie G.rotation B‖ ≤ U.card * 70000 * ‖B‖ := by
  rw [ha.local_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.S_comm e B).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 70 := by exact_mod_cast G.touch_cap U
  linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg B)]

theorem On.accel (ha : G.On U B) :
    ‖lie G.rotation (lie G.rotation B)‖ ≤
      U.card * (U.card + 2 : ℝ) * 70000^2 * ‖B‖ := by
  rw [ha.local_sum,lie_last]
  refine (norm_sum_le _ _).trans ?_
  have hm (e : E) : ‖lie G.rotation (lie (G.S e) B)‖ ≤
      (U.card + 2:ℝ) * 70000 * (1000 * ‖B‖) := by
    have hh := card_union_le (G.ends e) U
    rw [ends_card,add_comm] at hh
    apply ((G.on_S e).bracket ha).speed.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by norm_num))
      (G.S_comm e B) (norm_nonneg _) (by positivity)
  refine (sum_le_sum fun e _ => hm e).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 70 := by exact_mod_cast G.touch_cap U
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

end Net
end Lattice
end Plaquette
