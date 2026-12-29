module

public import Plaquette.Stream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Elementary calculus of the field inner product, divergence and rotation on periodic boxes. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem edge_comm (I J : Flow n) : edge I J = edge J I :=
  sum_congr rfl fun _ _ => dotProduct_comm _ _

theorem edge_nonneg (I : Flow n) : 0 ≤ edge I I :=
  sum_nonneg fun _ _ => size_pos _

theorem edge_add (I J K : Flow n) : edge I (J+K) = edge I J + edge I K := by
  simp only [edge,Pi.add_apply,dotProduct_add,sum_add_distrib]

theorem add_edge (I J K : Flow n) : edge (I+J) K = edge I K + edge J K := by
  simp only [edge,Pi.add_apply,add_dotProduct,sum_add_distrib]

theorem edge_sub (I J K : Flow n) : edge I (J-K) = edge I J - edge I K := by
  simp only [edge,Pi.sub_apply,dotProduct_sub,sum_sub_distrib]

theorem sub_edge (I J K : Flow n) : edge (I-J) K = edge I K - edge J K := by
  simp only [edge,Pi.sub_apply,sub_dotProduct,sum_sub_distrib]

theorem edge_smul (I J : Flow n) (a : ℝ) : edge I (a • J) = a * edge I J := by
  simp only [edge,Pi.smul_apply,dotProduct_smul,smul_eq_mul,Finset.mul_sum]

theorem smul_edge (I J : Flow n) (a : ℝ) : edge (a • I) J = a * edge I J := by
  rw [edge_comm,edge_smul,edge_comm]

theorem edge_zero (I : Flow n) : edge I 0 = 0 := by simp [edge]
theorem zero_edge (I : Flow n) : edge 0 I = 0 := by rw [edge_comm,edge_zero]

theorem component_sub (J K : Flow n) (a : Bool) :
    component (J-K) a = component J a - component K a := by
  simp [component,sum_sub_distrib]

theorem component_add (J K : Flow n) (a : Bool) :
    component (J+K) a = component J a + component K a := by
  simp [component,sum_add_distrib]

theorem mmass (z : Site n) (f : Face n) : ∑ x, ((shift n z - 1) *ᵥ f) x = 0 := by
  rw [sub_mulVec,one_mulVec]
  simp only [Pi.sub_apply,shift_at,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight z) f)

theorem slope_mass (f : Face n) (a : Bool) : component (slope f) a = 0 := by
  simp only [slope,component,along,Pi.neg_apply,sum_neg_distrib,mmass,neg_zero]

theorem rot_mass (f : Face n) (a : Bool) : component (rot f) a = 0 := by
  cases a <;>
    simp only [rot,component,along,ite_true,Bool.false_eq_true,ite_false,Pi.neg_apply,
      transpose_sub,transpose_one,shift_back,sum_neg_distrib,mmass,neg_zero]

theorem centered_net (J : Flow n) : ∑ x, net J x = 0 := by
  simp only [net,Fintype.sum_bool,along,Pi.neg_apply,Pi.add_apply,transpose_sub,
    transpose_one,shift_back,sum_neg_distrib,sum_add_distrib,mmass,add_zero,neg_zero]

theorem centered_curl (J : Flow n) : ∑ x, curl J x = 0 := by
  simp only [curl,along,Pi.sub_apply,sum_sub_distrib,mmass,sub_zero]

theorem never_flat {f : Face n} (hf : ∑ x, f x = 0) : flat f = f := by
  rw [flat,average,hf,zero_div,zero_smul,sub_zero]

theorem net_sub (J K : Flow n) : net (J-K) = net J - net K := by
  simp only [net,Pi.sub_apply,mulVec_sub,sum_sub_distrib,neg_sub,neg_sub_neg]

theorem curl_sub (J K : Flow n) : curl (J-K) = curl J - curl K := by
  simp only [curl,Pi.sub_apply,mulVec_sub]
  abel

theorem rot_sub (f g : Face n) : rot (f-g) = rot f - rot g := by
  funext a
  cases a <;> simp [rot,mulVec_sub]; abel

end Height
end Plaquette
