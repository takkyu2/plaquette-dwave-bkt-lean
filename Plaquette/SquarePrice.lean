module

public import Plaquette.SectorHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complete the square only after summing the perturbing currents. The sign of the harmonic offset is fixed by Flux.shift. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

theorem field_orthogonal (x y : Site n) (m : Winding) (h : Face n) :
    edge (rot h) (field x y m) = 0 := by
  rw [rot_adj,field,free_curl,dotProduct_zero]

theorem dir_cost (h : Face n) : cost (rot h) = h ⬝ᵥ (lap n *ᵥ h) := by rw [cost,rot_adj,curl_rot]

theorem orth_price (x y : Site n) (m : Winding) (h : Face n) :
    cost (field x y m + rot h) = (resistance x y + ∑ a, drift x y m a ^ 2) +
      h ⬝ᵥ (lap n *ᵥ h) := by
  rw [← field_cost,← dir_cost,cost,add_edge,edge_add,edge_add,field_orthogonal,
    edge_comm _ (rot h),field_orthogonal,zero_add,add_zero]
  rfl

theorem shift_cost (J A : Flow n) :
    cost (J-A) = cost J - 2*edge A J + cost A := by
  unfold cost
  rw [sub_edge,edge_sub,edge_sub,edge_comm J A]
  ring

def back (x y : Site n) (m : Winding) (k : Pinned n) (s : ℝ) :=
  s⁻¹ • (offset x y m + castH k)

theorem identity_price (x y : Site n) (m : Winding) (k : Pinned n) (A : Flow n)
    {s : ℝ} (hs : 0 < s) :
    let h := back x y m k s;
    -cost (realJ (wire x y m + cycleJ k)-A)/(2*s^2) =
      -(resistance x y + ∑ a, drift x y m a ^ 2)/(2*s^2) -
      (h ⬝ᵥ (lap n *ᵥ h))/2 + edge A (rot h)/s -
      cost A/(2*s^2) + edge A (field x y m)/s^2 := by
  have hr (z : Face n) : rot (s⁻¹ • z) = s⁻¹ • rot z := by
    funext a; cases a <;> simp [rot,mulVec_smul]
  dsimp only [back]
  rw [all_heights,shift_cost,orth_price,edge_add,hr,edge_smul,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

end Height
end Plaquette
