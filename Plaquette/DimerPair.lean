module

public import Plaquette.FabricFidelity
public import Plaquette.DimerOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Fidelity of the original, equal-weight average of the two molecular d-wave pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


def dWave (x : Grid n d) :=
  (1/2:ℝ) • (A.net.typed (x,false) true + A.net.typed (x,true) true)

def dCorr (μ : Sq κ →ₗ[ℝ] ℝ) (x y : Grid n d) := μ (A.dWave x * (A.dWave y)ᵀ)

theorem dWave_norm (x : Grid n d) : ‖A.dWave x‖ ≤ 1 := by
  rw [dWave,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [plus_cap (A.net.typed_bound (x,false) true) (A.net.typed_bound (x,true) true)]

variable {K : Sq κ} {u : ℝ}

theorem distinct_fidelity (h : Law (Gibbs.avg K)) (hu : 0 ≤ u) (hc : A.net.Cold (Gibbs.avg K) u)
    (s : Commute K A.net.tally) {x y : Grid n d} (he : x ≠ y) :
    |A.dCorr (Gibbs.avg K) x y - 2*m0 A.l^2 * A.bare (Gibbs.avg K) x y| ≤ 4*u := by
  have hf (i j : Bool) := abs_le.mp (A.net.fidelity h hu hc s
    (i:=(x,i)) (j:=(y,j)) (fun e => he (congrArg Prod.fst e)))
  rw [abs_le]
  simp only [dCorr,dWave,bare,east,transpose_smul,transpose_add,Matrix.smul_mul,Matrix.mul_smul,
    add_mul,mul_add,map_smul,map_add,smul_eq_mul]
  simp only [show A.net.lvl = A.l from rfl] at hf
  constructor <;> linarith only [hf true true,hf true false,hf false true,hf false false]

theorem bare_cap {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (x y : Grid n d) :
    |A.bare μ x y| ≤ 1/4 :=
  (h.bound _).trans ((product_le (A.east_norm x) (A.east_norm y)).trans (by norm_num))

theorem pair_fidelity (h : Law (Gibbs.avg K)) (hu : 0 ≤ u) (hc : A.net.Cold (Gibbs.avg K) u)
    (s : Commute K A.net.tally) (x y : Grid n d) :
    2*m0 A.l^2 * A.bare (Gibbs.avg K) x y - 4*u - (if x = y then 1 else 0) ≤
      A.dCorr (Gibbs.avg K) x y := by
  split
  · next he =>
    subst y
    have ht : 0 ≤ A.dCorr (Gibbs.avg K) x x := by
      simpa only [dCorr,transpose_transpose] using h.square (A.dWave x)ᵀ
    have hm : 0 ≤ m0 A.l := by linarith only [lower_overlap A.l]
    have hb := mul_le_mul_of_nonneg_left (abs_le.mp (A.bare_cap h x x)).2
      (by positivity : 0 ≤ 2 * m0 A.l^2)
    linarith only [hb,hu,ht,pow_le_pow_left₀ hm (upper_overlap A.l).le 2]
  · next he => linarith only [(abs_le.mp (A.distinct_fidelity h hu hc s he)).1]


end ArrayData

end Dimer
end Mol
end Plaquette
