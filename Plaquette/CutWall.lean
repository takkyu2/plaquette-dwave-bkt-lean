module

public import Plaquette.CutBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The folded electronic slice at any nonnegative time step. -/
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

variable (S : Solid n) (g : ℝ)


variable (a : Fin n) (b : Cycle d) {α : Type} (w : α → ℝ)

def board : Surface.Slice (Gate a d) (Fock (Strip a d)) α where
  stay u := w u • slab S g a b
  pass u i := Real.sqrt (w u * (g * channelRate S i.2.1 i.2.2.1)) • panelLink a i

theorem board_grade : Graded (board S g a b w) (Mirror.parity (Strip a d)) :=
  ⟨Mirror.parity_sq,fun _ => (slab_grade ..).scale _,fun _ _ => (merge_grade ..).scale _⟩

theorem board_rate (hg : 0 ≤ g) (hw : ∀ u, 0 ≤ w u) (u : α) :
    (board S g a b w).rate u = w u •
      (slab S g a b ⊗ₖ (1:Op (Strip a d)) + (1:Op (Strip a d)) ⊗ₖ slab S g a b +
        fence S g a d) := by
  have hp (i : Gate a d) :
      (board S g a b w).pass u i ⊗ₖ (board S g a b w).pass u i =
      w u • ((g * channelRate S i.2.1 i.2.2.1) • (panelLink a i ⊗ₖ panelLink a i)) := by
    simp only [board,smul_kronecker,kronecker_smul,smul_smul,
      Real.mul_self_sqrt (mul_nonneg (hw u) (mul_nonneg hg (rate_nn S _ _)))]
  rw [Surface.Slice.rate]
  simp only [fence,hp,Finset.smul_sum,smul_add]
  simp only [board,smul_kronecker,kronecker_smul]

theorem board_push (hd : 0 < d) (he : Even d) (hg : 0 ≤ g) (hw : ∀ u, 0 ≤ w u) (u : α) :
    (-w u) • ((S.transfer hd).total g) = (foldMap a b).push ((board S g a b w).rate u) := by
  rw [board_rate S g a b w hg hw,map_smul,map_add,map_add,push_fence S g a b he,neg_smul,
    ← smul_neg,divide S g a b hd]
  rfl

end Fold


end Dimer
end Mol
end Plaquette
