module

public import Plaquette.CutBus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Both directions of transfer between unequal orbitals at the reflection plane. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

theorem across_up (i j : ι) :
    (Mirror.port e r).push (create order i ⊗ₖ create order j) =
      r.val j • Plaquette.hop order (e (.inl i)) (e (.inr j)) := by
  rw [Plaquette.hop,← left_up e r,← right_up e r,← Signed.push_transpose,← map_mul,lC,rC,
    ← kroneckerMap_transpose,parity_T,transpose_smul,transpose_transpose,← mul_kronecker_mul,
    one_mul,Matrix.mul_assoc,Mirror.parity_sq,mul_one,kronecker_smul,map_smul,smul_smul,r.sq,one_smul]

theorem across_down (i j : ι) :
    (Mirror.port e r).push ((create order i)ᵀ ⊗ₖ (create order j)ᵀ) =
      r.val j • Plaquette.hop order (e (.inr j)) (e (.inl i)) := by
  rw [kroneckerMap_transpose,Signed.push_transpose,across_up,transpose_smul,Plaquette.hop,
    transpose_mul,transpose_transpose,Plaquette.hop]

theorem across_mode (i j : ι) :
    (Mirror.port e r).push (∑ q, modeOp q i ⊗ₖ modeOp q j) =
      r.val j • corrHop (e (.inl i)) (e (.inr j)) := by
  rw [Fintype.sum_bool]
  simp only [modeOp,ite_true,Bool.false_eq_true,ite_false,map_add,across_up,across_down,
    corrHop,smul_add,add_comm]

def arch (v w : Orb ↪ ι) (k : Port) :=
  ∑ q, signal v k q ⊗ₖ signal w k q

theorem arch_expand (v w : Orb ↪ ι) (k : Port) :
    arch v w k = ∑ b, ∑ c, (factor k b * factor k c) •
      ∑ q, modeOp q (v (prong k b)) ⊗ₖ modeOp q (w (prong k c)) := by
  simp only [arch,signal,Fintype.sum_bool,add_kronecker,kronecker_add,smul_kronecker,
    kronecker_smul,smul_smul,smul_add,mul_comm (factor k true) (factor k false)]
  abel

theorem arch_push (v w : Orb ↪ ι) {y : ℝ} (hr : ∀ j, r.val (w j) = y) (k : Port) :
    (Mirror.port e r).push (arch v w k) = y • channel (land e false v) (land e true w) k := by
  rw [arch_expand,channel]
  simp only [map_sum,map_smul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum,← map_sum,across_mode,hr,smul_comm]
  rfl

end Fold


end Dimer
end Mol
end Plaquette
