module

public import Plaquette.LawsField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Exact three-part decomposition of a real current. The transverse part is given by the mean-zero Green inverse. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def driver (J : Flow n) := inverseL n *ᵥ net J
def lift (J : Flow n) := inverseL n *ᵥ curl J
def free (J : Flow n) := J - rot (lift J)
def remain (J : Flow n) := free J - slope (driver J)
def constant (n : ℕ) (b : Bool → ℝ) : Flow n := fun i _ => b i / (side n:ℝ)
def flux (J : Flow n) (i : Bool) := component J i/(side n:ℝ)

theorem free_net (J : Flow n) : net (free J) = net J := by
  rw [free,net_sub,net_rot,sub_zero]

theorem free_curl (J : Flow n) : curl (free J) = 0 := by
  rw [free,lift,curl_sub,curl_rot,green_solve,never_flat (centered_curl J),sub_self]

theorem free_mass (J : Flow n) (i : Bool) : component (free J) i = component J i := by
  rw [free,component_sub,rot_mass,sub_zero]

theorem remain_zero (J : Flow n) : net (remain J) = 0 ∧ curl (remain J) = 0 := by
  rw [remain,driver,curl_sub,free_curl,curl_slope,sub_zero,net_sub,
    free_net,net_slope,green_solve,never_flat (centered_net J),sub_self]
  trivial

theorem harmonic_part (J : Flow n) (a : Bool) : lap n *ᵥ remain J a = 0 := by
  rw [lap_decomp,(remain_zero J).1,(remain_zero J).2]
  cases a <;> simp [slope,rot]

theorem remain_eq (J : Flow n) : remain J = constant n (flux J) := by
  funext i x
  have he : average (remain J i) = flux J i/(side n:ℝ) := by
    change component (remain J) i / vol n = _
    rw [remain,component_sub,slope_mass,free_mass,sub_zero,flux,← div_mul_eq_div_div,vol,sq]
  have hh := congrFun (harmonic (harmonic_part J i)) x
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,he] at hh
  exact hh

theorem free_eq (J : Flow n) : free J = slope (driver J) + constant n (flux J) := by
  have h := remain_eq J
  rw [remain,sub_eq_iff_eq_add] at h
  exact h.trans (add_comm ..)

theorem decompose (J : Flow n) :
    J = rot (lift J) + (slope (driver J) + constant n (flux J)) := by
  rw [← free_eq,free,add_sub_cancel]

theorem flat_lift (J : Flow n) :
    ∑ x, lift J x = 0 := green_center _

theorem harmonic_cost (n : ℕ) (b : Bool → ℝ) :
    cost (constant n b) = ∑ a, b a ^ 2 := by
  have hs : 0 < (side n:ℝ) := by unfold side; positivity
  rw [cost,edge]
  refine sum_congr rfl fun i _ => ?_
  simp only [constant,dotProduct,sum_const,nsmul_eq_mul,card_univ,card_site,Nat.cast_pow]
  field_simp

theorem orthogonal (J : Flow n) (b : Bool → ℝ) (h : ∀ a, component J a = 0) :
    edge (constant n b) J = 0 := by
  rw [edge]
  refine sum_eq_zero fun i _ => ?_
  change (∑ x, b i / (side n:ℝ) * J i x) = 0
  rw [← Finset.mul_sum,show ∑ x, J i x = 0 from h i,mul_zero]

theorem free_cost (J : Flow n) :
    cost (free J) = net J ⬝ᵥ (inverseL n *ᵥ net J) + ∑ a, flux J a ^ 2 := by
  rw [free_eq,cost,add_edge,edge_add,edge_add,
    edge_comm (slope (driver J)) (constant n (flux J)),
    orthogonal _ _ (slope_mass (driver J)),
    net_adj,net_slope,driver,green_solve,never_flat (centered_net J),
    dotProduct_comm _ (net J),add_zero,zero_add]
  rw [← harmonic_cost n]
  rfl

end Height
end Plaquette
