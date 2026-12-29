module

public import Plaquette.Twig
public import Plaquette.PlumBond

/-! Extract the hopping matrix between consecutive cells by a CAR commutator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

theorem push_one (i j k : I) (hj : j ≠ k) :
    bracket (corrHop i j) (create order k) = if i = k then create order j else 0 := by
  rw [bracket,corrHop,add_mul,mul_add,add_sub_add_comm,hop_bracket order order_injective,
    hop_bracket order order_injective,ite_eq_right hj,zero_add]

theorem push_orbit (v w : Orb ↪ I) (h : ∀ i j, w i ≠ v j) (ξ : ℝ) (i : Orb) :
    bracket (conduit v w ξ) (create order (v i)) =
      ∑ j, orbit ξ i j • create order (w j) := by
  rw [through_matrix ξ (fun j => create order (w j)) i]
  simp only [conduit,channel,bracket,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← bracket,push_one _ _ _ (h _ _)]
  simp only [v.injective.eq_iff]

theorem skip_orbit (v w : Orb ↪ I) (x : I) (hv : ∀ i, v i ≠ x) (hw : ∀ i, w i ≠ x)
    (ξ : ℝ) : bracket (conduit v w ξ) (create order x) = 0 := by
  simp only [conduit,channel,bracket,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  refine sum_eq_zero fun k _ => ?_
  apply smul_eq_zero_of_right
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  rw [← bracket,push_one _ _ _ (hw _),ite_eq_right (hv _),smul_zero]

theorem push_bus (v w : Station I) (hv : ∀ p q i j, v p i = v q j → p = q)
    (hw : ∀ p q i j, w p i ≠ v q j) (ξ ζ : ℝ) (q : Bool) (i : Orb) :
    bracket (bus v w ξ ζ) (create order (v q i)) =
      ∑ t, fare ζ q t • (∑ j, orbit ξ i j • create order (w t j)) := by
  simp only [bus,bracket,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [sum_eq_single_of_mem q (mem_univ _)]
  · exact sum_congr rfl fun t _ => congrArg (fun Y => fare ζ q t • Y)
      (push_orbit _ _ (hw t q) _ _)
  intro u _ he
  refine sum_eq_zero fun t _ => ?_
  rw [← bracket,skip_orbit _ _ _ (fun j h => he (hv u q j i h)) (fun j => hw t q j i),
    smul_zero]

end Fold
end Dimer
end Mol
end Plaquette
