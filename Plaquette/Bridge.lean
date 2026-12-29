module

public import Plaquette.Shadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exchange bounds for the two signs at the tuned crossing. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor


theorem tune24 : B24 center 2 tuned < 39.3 := by
  have h := sent_ceiling (false,true) false false
  change B24 center 2 tuned < _
  change resol exactSym (parallel (false,true)) (parallel (false,true)) ≤
    10/7 * br (parallel (false,true)) (parallel (false,true)) +
    (19.49-10/7)*(phiWeight false * 1) at h
  have he : parallel (false,true) = srcSB center := by rw [parallel_eq,kets_eq]; rfl
  rw [he] at h
  exact lt_of_le_of_lt h (by linarith only [tuneSB.2,phi_cap.2])

theorem tuneJ : 73.6 < J center 2 tuned ∧ J center 2 tuned < 78.6 ∧
    Bplus center 2 tuned < 78.6 ∧ 66 < anis center 2 tuned := by
  have h := center_matches.boundMinus
  obtain ⟨hp,hq⟩ := split_resol center 2 tuned
  refine ⟨center_J,?_,?_,?_⟩
  · unfold J
    linarith [tune24]
  · linarith [tune24]
  · rw [anis_eq]
    linarith [center_J,center_matches.bound22.2,center_matches.bound44.2]

def via (i j : Labels) := resol exactSym (opposite i) (opposite j)
def balance (X : Two) := electrons.mat * X - X * electrons.matᵀ
def excess (v : Labels) := count v.1 - count v.2

theorem balance_adj (X Y : Two) : br (balance X) Y = br X (balance Y) := by
  rw [balance,balance,br_sub,sub_br,br,br,br,br,transpose_mul,transpose_mul,
    transpose_transpose,number_sym.eq,Matrix.mul_assoc electrons.mat Xᵀ Y,
    trace_mul_comm electrons.mat]
  simp only [Matrix.mul_assoc]

theorem balance_comm (X : Two) : joint exactH (balance X) = balance (joint exactH X) := by
  simp only [balance,joint,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc,exactH,base_comm]
  have e := congrArg Matrix.transpose (base_comm center 2 tuned)
  rw [transpose_mul,transpose_mul] at e
  rw [Matrix.mul_assoc X (base center 2 tuned)ᵀ,Matrix.mul_assoc X electrons.matᵀ,e]
  abel

theorem balance_directed (a b t : Bool) :
    balance (directed a b t t) = (count a-count b) • directed a b t t := by
  have he := congrArg Matrix.transpose (directed_left b a t t)
  rw [transpose_mul,transpose_smul,directed_tr] at he
  rw [balance,he,directed_left,← sub_smul]
  have hx : (chart a t:ℝ) - (chart b t:ℝ) = count a-count b := by
    cases a <;> cases b <;> cases t <;> norm_num [chart,count]
  rw [hx]

theorem balance_opposite (v : Labels) : balance (opposite v) = excess v • opposite v := by
  have e (X Y : Two) : balance (X-Y) = balance X - balance Y := by
    simp only [balance,Matrix.mul_sub,Matrix.sub_mul]
    abel
  simp only [opposite,sent,Bool.not_false,Bool.not_true,e,balance_directed,excess,smul_sub]

theorem via_sym (i j : Labels) : via i j = via j i := resol_swap _ _ _
theorem via_nonneg (i : Labels) : 0 ≤ via i i := resol_nonneg center_matches.nonneg _

theorem via_off {i j : Labels} (h : excess i ≠ excess j) : via i j = 0 := by
  have hs (v : Labels) := (sent_band false true v).solve (by norm_num [edgeGap])
  have t (v : Labels) (Z : Two) :
      br (opposite v) Z = br (green exactSym (opposite v)) (joint exactH Z) := by
    rw [← joint_adj exactSym]; exact congrArg (fun Y => br Y Z) (hs v).symm
  have e : excess i * via i j = excess j * via i j := by
    rw [via,resol,← br_smul,← balance_opposite,balance_adj,t,t i (green exactSym _),
      balance_comm,show joint exactH (green exactSym (opposite j)) = opposite j from hs j,
      balance_opposite,smul_br]
  by_contra hh
  exact h (mul_right_cancel₀ hh e)

theorem via_ss : via (false,false) (false,false) ≤ 84 := by
  have he := sent_ceiling (false,false) false true
  apply le_trans he
  have hp := opposite_bound (false,false)
  unfold opposite at hp
  simp only
  linarith only [hp,pow_le_pow_left₀ phi_cap.1 phi_cap.2 2]

theorem via_bb : via (true,true) (true,true) ≤ 30 := by
  apply le_trans (sent_ceiling (true,true) false true)
  have hp := opposite_bound (true,true)
  unfold opposite at hp
  change _ + _ * ((1:ℝ)*1) ≤ _
  linarith only [hp]

theorem via_sb {a b : Bool} (h : a ≠ b) : via (a,b) (a,b) ≤ 12 := by
  have he : Above exactSym (opposite (a,b)) 0.7 := by
    apply above_sub
    · exact directed_high (by cases a <;> cases b <;> simp_all)
    · exact directed_high (by cases a <;> cases b <;> simp_all)
  have hb : 0.7 * via (a,b) (a,b) ≤ 8 :=
    (he.bound (by norm_num)).trans (opposite_bound _)
  linarith

end Local
end Plaquette
