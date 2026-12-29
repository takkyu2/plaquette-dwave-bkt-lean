module

public import Plaquette.PoissonPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Hodge projection of an arbitrary perturbation, with no assumption on its sign or support. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


theorem rot_add (f g : Face n) : rot (f+g) = rot f + rot g := by
  funext a; cases a <;> simp [rot,mulVec_add,add_comm]

theorem lift_sub (I J : Flow n) : lift (I-J) = lift I-lift J := by
  rw [lift,curl_sub,mulVec_sub]; rfl

theorem free_sub (I J : Flow n) : free (I-J) = free I-free J := by
  unfold free; rw [lift_sub,rot_sub]; abel

theorem free_projection (I J : Flow n) : edge (free I) (free J) = edge I (free J) := by
  rw [show free I = I - rot (lift I) from rfl,sub_edge,rot_adj,free_curl,dotProduct_zero,sub_zero]

theorem project_cost (J : Flow n) : cost (free J) = cost J - Jacobi.q (inverseL n) (curl J) := by
  rw [cost,free_projection,free,edge_sub,edge_comm J (rot _),rot_adj,dotProduct_comm (lift _)]
  rfl

theorem free_loss (J : Flow n) : Jacobi.q (inverseL n) (curl J) ≤ cost J :=
  sub_nonneg.mp ((project_cost J) ▸ (edge_nonneg (free J) : 0 ≤ cost (free J)))

theorem all_price (J : Flow n) (f : Face n) :
    cost (J + rot f) = cost (free J) + Jacobi.q (lap n) (f + lift J) := by
  have he : J + rot f = free J + rot (f + lift J) := by rw [rot_add,free]; abel
  rw [he,cost,add_edge,edge_add,edge_add,edge_comm _ (rot (f+_)),rot_adj,free_curl,
    dotProduct_zero,zero_add,add_zero,← cost,← cost,dir_cost,Jacobi.q]

def realWeight (K : ℝ) (J : Flow n) :=
  Complex.exp ((↑(-cost J/(2*K):ℝ)):ℂ)
def rough (K : ℝ) (J : Flow n) (h : Pinned n) := realWeight K (J + rot (castH h))

theorem rough_eq (K : ℝ) (J : Flow n) (h : Pinned n) :
    rough K J h = realWeight K (free J) * thetaPrice K (lift J) h := by
  rw [rough,realWeight,all_price,neg_add,add_div,Complex.ofReal_add,Complex.exp_add]
  rfl

variable {K : ℝ}

theorem rough_sum (hk : 0 < K) (J : Flow n) : Summable (rough K J) :=
  ((pin_sum hk (lift J)).mul_left (realWeight K (free J))).congr fun h => (rough_eq _ _ h).symm

theorem poisson_field (n : ℕ) (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : Flow n,
      (∑' h, rough K J h) = (c:ℂ)*realWeight K (free J)*(∑' m, vortex K (lift J) m) := by
  obtain ⟨c,hc,he⟩ := poisson_pin n hk
  refine ⟨c,hc,fun J => ?_⟩
  simp_rw [rough_eq]
  rw [tsum_mul_left,he,mul_left_comm,← mul_assoc]

end Height
end Plaquette
