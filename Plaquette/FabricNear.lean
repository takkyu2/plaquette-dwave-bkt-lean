module

public import Plaquette.FabricEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Commuting operators away from an edge and the local speed of a molecular rotation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

def On (s : Finset I) (B : Sq κ) : Prop := ∀ i ∉ s, ∀ A, Commute ((G.site i).atSite A) B

variable {G} {s t : Finset I} {A B : Sq κ}
theorem On.tr (ha : G.On s A) : G.On s Aᵀ := by
  intro i hi X
  have h := commute_tr (ha i hi Xᵀ)
  rwa [Rep.tr,transpose_transpose] at h

theorem On.weaken (ha : G.On s A) (he : s ⊆ t) : G.On t A :=
  fun i hi => ha i (fun h => hi (he h))

theorem On.plus (ha : G.On s A) (hb : G.On s B) : G.On s (A+B) :=
  fun i hi X => (ha i hi X).add_right (hb i hi X)
theorem On.minus (ha : G.On s A) (hb : G.On s B) : G.On s (A-B) :=
  fun i hi X => (ha i hi X).sub_right (hb i hi X)
theorem On.mul (ha : G.On s A) (hb : G.On s B) : G.On s (A*B) :=
  fun i hi X => (ha i hi X).mul_right (hb i hi X)
theorem On.scale (ha : G.On s A) (r : ℝ) : G.On s (r • A) :=
  fun i hi X => (ha i hi X).smul_right r

theorem On.bracket (ha : G.On s A) (hb : G.On t B) : G.On (s ∪ t) (lie A B) := by
  have x := ha.weaken (show s ⊆ s ∪ t from subset_union_left)
  have y := hb.weaken (show t ⊆ s ∪ t from subset_union_right)
  exact (x.mul y).minus (y.mul x)

variable (G) (e : E)

theorem on_one (i : I) {X : Op Orb} (he : Commute parity X) :
    G.On {i} ((G.site i).atSite X) :=
  fun j hj A => (G.outside (by simpa using hj : j ≠ i)).right he A

theorem on_P : G.On (G.ends e) (G.P e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact ((G.outside hi.1).right (Duo.low_pass G.lvl) B).mul_right ((G.outside hi.2).right (Duo.low_pass G.lvl) B)

theorem on_T : G.On (G.ends e) (G.T e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact (beam_far _ _ (G.outside hi.1) (G.outside hi.2) B).smul_right _

theorem on_X : G.On (G.ends e) (G.X e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact (Duo.move_far (G.apart e) (self_match _) (G.outside hi.1) (G.outside hi.2) B).smul_right _

theorem on_S : G.On (G.ends e) (G.S e) := (G.on_X e).minus (G.on_X e).tr
theorem on_O : G.On (G.ends e) (G.O e) :=
  ((G.on_T e).mul (G.on_P e)).plus ((G.on_P e).mul (G.on_T e))
theorem on_Y : G.On (G.ends e) (G.Y e) := (G.on_T e).minus ((G.on_O e).scale _)
theorem on_R : G.On (G.ends e) (G.R e) := (G.on_T e).minus (G.on_O e)

variable {G} {U : Finset I} {B : Sq κ}

theorem On.block (ha : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (G.T e) B ∧ Commute (G.P e) B ∧ Commute (G.A e) B := by
  rw [in_touch,not_or] at he
  have hl := ha _ he.1
  have hr := ha _ he.2
  refine ⟨?_,(hl _).mul_left (hr _),(hl _).add_left (hr _)⟩
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun _ _ =>
    (((hl _).mul_left (hr _)).smul_left _).sub_left (((hl _).mul_left (hr _)).smul_left _)

theorem On.mixer (ha : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (G.X e) B := by
  obtain ⟨ht,hp,hk⟩ := ha.block he
  apply commute_range (G.A_sym e) _ hk
  · rw [G.AX]
    exact ht.mul_left hp
  · obtain ⟨Y,hY⟩ := Duo.move_range (G.apart e) G.lvl G.lvl.U G.lvl.d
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

theorem X_norm : ‖G.X e‖ ≤ 800 := by
  rw [X,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (G.amplitude e) (Duo.move_cost (G.apart e) (self_match _))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem T_norm : ‖G.T e‖ ≤ 32 := by
  rw [T,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (G.amplitude e) (short_beam _ _)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem S_norm : ‖G.S e‖ ≤ 1600 :=
  (minus_cap (G.X_norm e) ((norm_tr _).le.trans (G.X_norm e))).trans (by norm_num)

theorem O_norm : ‖G.O e‖ ≤ 64 := by
  have hp := short (G.P_proj e)
  exact (plus_cap (product_le (G.T_norm e) hp)
    (product_le hp (G.T_norm e))).trans (by norm_num)

theorem Y_norm : ‖G.Y e‖ ≤ 64 := by
  have ho : ‖(1/2:ℝ) • G.O e‖ ≤ 32 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [G.O_norm e]
  exact (minus_cap (G.T_norm e) ho).trans (by norm_num)

theorem R_norm : ‖G.R e‖ ≤ 96 :=
  (minus_cap (G.T_norm e) (G.O_norm e)).trans (by norm_num)

theorem S_comm (B : Sq κ) : ‖lie (G.S e) B‖ ≤ 4000 * ‖B‖ := by
  exact (lie_norm _ _).trans (mul_le_mul_of_nonneg_right (by linarith [G.S_norm e]) (norm_nonneg _))

variable {G} [DecidableEq E]

theorem On.speed (ha : G.On U B) :
    ‖lie G.rotation B‖ ≤ U.card * 280000 * ‖B‖ := by
  rw [ha.local_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.S_comm e B).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 70 := by exact_mod_cast G.touch_cap U
  linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg B)]

theorem On.accel (ha : G.On U B) :
    ‖lie G.rotation (lie G.rotation B)‖ ≤
      U.card * (U.card + 2 : ℝ) * 280000^2 * ‖B‖ := by
  rw [ha.local_sum,lie_last]
  refine (norm_sum_le _ _).trans ?_
  have hm (e : E) : ‖lie G.rotation (lie (G.S e) B)‖ ≤
      (U.card + 2:ℝ) * 280000 * (4000 * ‖B‖) := by
    have hh := card_union_le (G.ends e) U
    rw [ends_card,add_comm] at hh
    apply ((G.on_S e).bracket ha).speed.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by norm_num))
      (G.S_comm e B) (norm_nonneg _) (by positivity)
  refine (sum_le_sum fun e _ => hm e).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 70 := by exact_mod_cast G.touch_cap U
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

end Fabric
end Mol
end Plaquette
