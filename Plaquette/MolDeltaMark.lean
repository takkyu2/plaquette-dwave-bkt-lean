module

public import Plaquette.DeltaPart
public import Plaquette.MolStablePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Multiplication by a bounded function of total number respects both the seam law and every cell parity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
open Molecule
variable {n : ℕ}
variable {r m : ℕ}

theorem marked_molecule {Y : Op (Mode n (Orb r m))}
    (hy : Visible Y) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    Mol.Seam.Test (marked Y f) := by
  have hh : Mol.Seam.Test (block none Y) := by
    rcases hy with rfl|⟨u,v,x,y,rfl⟩
    · rw [identity]; exact Mol.Seam.test_id
    exact Mol.Seam.test_pair u v x y
  have hb (i j : Mol.Seam.RealIndex n r m) :
      |marked Y f i j| ≤ |block none Y i j| := by
    rw [marked,diagonal_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
  refine ⟨⟨fun i => (sum_le_sum (fun j _ => hb i j)).trans (hh.bound.1 i),
    fun i => (sum_le_sum (fun j _ => hb j i)).trans (hh.bound.2 i)⟩,
    fun i j h => hh.keep i j ?_⟩
  rw [marked,diagonal_mul] at h
  exact right_ne_zero_of_mul h

end Bank
end Plaquette
