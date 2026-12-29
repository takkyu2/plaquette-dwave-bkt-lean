module

public import Plaquette.DimerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Sum of all physical pair matrix elements and the one-cell diagonal loss. -/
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


open Crystal.Light

theorem total_fidelity {K : Sq κ} {u : ℝ}
    (h : Law (Gibbs.avg K)) (hu : 0 ≤ u) (hc : A.net.Cold (Gibbs.avg K) u)
    (s : Commute K A.net.tally) :
    2*m0 A.l^2 * (∑ x, ∑ y, A.bare (Gibbs.avg K) x y) - 4*u*vol n d^2 - vol n d ≤
      ∑ x, ∑ y, A.dCorr (Gibbs.avg K) x y := by
  refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => A.pair_fidelity h hu hc s x y)
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true,vol]
  exact le_of_eq (by ring)

theorem strong_sum {K : Sq κ} {u : ℝ}
    (h : Law (Gibbs.avg K)) (hu : 0 ≤ u) (hc : A.net.Cold (Gibbs.avg K) u)
    (s : Commute K A.net.tally) (hv : 10^12 ≤ vol n d) (hw : u ≤ 1/10^12)
    (he : 0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (Gibbs.avg K) x y) :
    0.000105 * vol n d ^ 2 ≤ ∑ x, ∑ y, A.dCorr (Gibbs.avg K) x y := by
  refine le_trans ?_ (A.total_fidelity h hu hc s)
  have hr := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * m0 A.l ^ 2)
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (lower_overlap A.l).le 2) (sq_nonneg (vol n d))
  linarith only [hr,hp,mul_le_mul_of_nonneg_right hw (sq_nonneg (vol n d)),
    mul_le_mul_of_nonneg_right hv (vol_pos n d).le,sq_nonneg (vol n d)]


end ArrayData

end Dimer
end Mol
end Plaquette
