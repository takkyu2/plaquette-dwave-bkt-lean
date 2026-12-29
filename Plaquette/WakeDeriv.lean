module

public import Plaquette.WakePatch
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Logarithmic-derivative estimate at an arbitrary real background. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Metric
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) {k : Option ℕ} {β : ℝ}

def Quiet (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) :=
  Room (localGen c k β n) (edgeGen c k β)

def zRatio (c : Cell P I E) (k : Option ℕ) (β : ℝ) (θ : LinkField n) :=
  (allTrace (localGen c k β n) (edgeGen c k β) θ).re

variable (hk : valid (Mode n P) k) (hr : Quiet c n k β) (i : Bool) (hp : Pure θ)
include hk hr hp

theorem patch_limit (x : Site n) (s : Finset (Bond n)) :
    ‖along (piece (localGen c k β n) (edgeGen c k β) 1 x s)
      θ (patch x s (seam i))‖ ≤
      (96 * (1/2 : ℝ)^side n * zRatio c k β θ / eps n) * mass x s := by
  let := sector_nonempty hk
  have hz : 0 < zRatio c k β θ := pos (localGen_symm c k β n) hp _
  have ht := eps_pos n
  have hm := mass_pos x s
  rcases lt_or_ge s.card (side n) with hs|hs
  · rw [flat_along c k β i x s hs,norm_zero];positivity
  let p := piece (localGen c k β n) (edgeGen c k β) 1 x s
  let f (z : ℂ) := p (θ + z • patch x s (seam i))
  have ha : Differentiable ℂ p := piece_holo _ _ _ _ _
  have hf : Differentiable ℂ f :=
    ha.comp (((differentiable_id (𝕜 := ℂ) (E := ℂ)).smul_const
      (patch x s (seam i))).const_add _)
  rw [← (line_deriv ha θ (patch x s (seam i))).deriv,div_mul_eq_mul_div]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hf.diffContOnCl
  intro z h
  rw [mem_sphere,dist_zero_right] at h
  have hu (e : Bond n) : ‖(z • patch x s (seam i)) e‖ ≤ eps n := by
    simpa using two_fields i x s h.le (show ‖(0:ℂ)‖ ≤ eps n by simpa using ht.le) e
  have he := piece_limit (localGen_symm c k β n) hr hp hu x s hs
  rw [mul_right_comm] at he
  exact he

theorem logarithmic :
    ‖along (allTrace (localGen c k β n) (edgeGen c k β)) θ (seam i)‖ ≤
      (side n : ℝ)^2 * (96 * (1/2 : ℝ)^side n * zRatio c k β θ / eps n) := by
  change ‖along (linkTrace (localGen c k β n) (edgeGen c k β) 1 1) θ (seam i)‖ ≤ _
  rw [along_group]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => root_bound x _
    (fun s _ => patch_limit c hk hr i hp x s))).trans_eq ?_)
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]

end Wake
end Plaquette
