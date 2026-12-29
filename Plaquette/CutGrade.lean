module

public import Plaquette.CutMolecule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The whole embedded onsite contribution has even fermion parity. -/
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
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem grade_sub {X Y : Op ι} {r : ℝ} (h : Grade (Mirror.parity ι) X r)
    (k : Grade (Mirror.parity ι) Y r) : Grade (Mirror.parity ι) (X-Y) r := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y]; exact h.add (k.scale _)

theorem grade_num (i : ι) : Grade (Mirror.parity ι) (number i) 1 := by
  rw [← occupancy order]
  have h := (mode_grade i false).mul (mode_grade i true)
  rw [neg_mul_neg,one_mul] at h
  exact h

theorem grade_core (v : Orb ↪ ι) (l : Levels) (p : ℝ) (σ : Bool) :
    Grade (Mirror.parity ι) (atCore v l p σ) 1 := by
  have hb (i j) : Grade (Mirror.parity ι) (band v i j) 1 :=
    Grade.sum fun _ _ => (corr_grade _ _).scale _
  have hu : Grade (Mirror.parity ι) (repel v) 1 :=
    Grade.sum fun _ _ => (hub_grade _ _).scale _
  have hc (i) : Grade (Mirror.parity ι) (countAt v i) 1 := (grade_num _).add (grade_num _)
  rw [structure_core]
  have h₁ := ((hb 0 4).add (hb 1 4)).add ((hb 2 5).add (hb 3 5))
  have h₂ := ((hb 0 6).add (hb 1 6)).add ((hb 2 6).add (hb 3 6))
  have h₃ := (grade_sub (hb 0 1) (hb 2 3)).scale l.d
  have h₄ := (grade_sub ((hc 0).add (hc 1)) ((hc 2).add (hc 3))).scale l.μ
  have h₅ := (grade_sub (hc 4) (hc 5)).scale l.α
  exact (hu.scale _).add (((h₁.add (h₂.scale _)).add (((h₃.add h₄).add h₅).scale _)).scale _)

end Fold


end Dimer
end Mol
end Plaquette
