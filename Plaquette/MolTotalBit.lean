module

public import Plaquette.MolTally
public import Plaquette.MolRigSpace
public import Plaquette.TotalBit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Coarse charge is the complete sum over molecules and both physical spins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

abbrev Face (r m : ℕ) := Bead r × Copy m
abbrev RealIndex (n r m : ℕ) := Sector (Modes n r m) none
abbrev Labels (n r m : ℕ) := RealIndex n r m × Bool

def fixture (x : Site n) (z : Face r m) := Track.place (x,z.1) z.2

def doubled (n r m : ℕ) := (Amplify.grand (Modes n r m)).trans (Amplify.twice _)

theorem doubled_op (A : Op (Modes n r m)) :
    (doubled n r m).op A = dbl (liftR (block none A)) := Amplify.twice_op _

def localRep (x : Site n) (z : Face r m) :=
  amplified (doubled n r m) (install (fixture x z) z.2.1)

def totalCount (x : Site n) (s : Space n r m) := ∑ z, tally (fixture x z) s
def pbit (i : Labels n r m) (x : Site n) := oddBit (totalCount x i.1.val)

theorem count_real (x : Site n) (s : Space n r m) :
    (totalCount x s : ℝ) =
      charge (Plaquette.field (fun y => if y = x then 1 else 0)) s := by
  let f := fun i : Modes n r m => if i ∈ s then
    (if i.1 = x then (1:ℝ) else 0) else 0
  have hs : charge (Plaquette.field (fun y => if y = x then 1 else 0)) s = ∑ i, f i := by
    simp only [charge,Plaquette.field,f,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hs,Fintype.sum_prod_type,sum_eq_single_of_mem x (mem_univ _)]
  · simp only [totalCount,tally,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    have he (z : Face r m) :
        (∑ i, if fixture x z i ∈ s then (1:ℝ) else 0) =
          ∑ j, ∑ b, f (x,(z.1,z.2,j),b) := by
      rw [← Fintype.sum_prod_type (f:=fun p : Atom × Bool => f (x,(z.1,z.2,p.1),p.2)),
        ← Equiv.sum_comp (spinMap z.2.1)]
      refine sum_congr rfl fun i _ => ?_
      simp only [fixture,place_eq,f,ite_true]
      rfl
    simp only [he,Face,Molecule.Orb,Fintype.sum_prod_type]
  intro y _ hy
  simp [f,hy]

end Seam
end Mol
end Plaquette
