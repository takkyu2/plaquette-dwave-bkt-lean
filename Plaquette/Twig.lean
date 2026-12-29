module

public import Plaquette.PlumSpan
public import Plaquette.CutWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Full orbital rank of the physical seven-site contact. -/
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

def orbitalVector (k : Port) (i : Orb) : ℝ := ∑ c, if prong k c = i then factor k c else 0

def orbit (ξ : ℝ) := gram orbitalVector (weight ξ)

theorem weight_pos (S : Solid n) (k : Port) : 0 < weight S.ξ k := by
  cases k
  · rw [weight]
    apply div_pos (sub_pos.mpr (S.complement.2.trans_lt ?_)) (by norm_num)
    norm_num
  exact S.complement.1

theorem orbit_pos (S : Solid n) : (orbit S.ξ).PosDef := by
  apply Plum.definite (weight_pos S)
  intro i
  refine ⟨.inr i,?_⟩
  funext j
  simp [orbitalVector,prong,factor,Pi.single_apply,eq_comm]

omit [DecidableEq I] [Fintype I] in
theorem send_vector (k : Port) (V : Orb → Op I) :
    ∑ j, orbitalVector k j • V j = ∑ c, factor k c • V (prong k c) := by
  simp only [orbitalVector,Finset.sum_smul,ite_smul,zero_smul]
  rw [sum_comm]
  simp

omit [DecidableEq I] [Fintype I] in
theorem through_matrix (ξ : ℝ) (V : Orb → Op I) (i : Orb) :
    ∑ j, orbit ξ i j • V j = ∑ k, weight ξ k • ∑ b, ∑ c,
      (factor k b * factor k c) • (if prong k b = i then V (prong k c) else 0) := by
  rw [orbit,apply_gram]
  simp only [send_vector]
  simp only [orbitalVector,Finset.sum_smul]
  simp only [Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  split <;> simp [smul_smul]

end Fold
end Dimer
end Mol
end Plaquette
