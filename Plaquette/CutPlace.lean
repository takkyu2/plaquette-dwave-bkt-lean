module

public import Plaquette.CutBus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Embedding of molecular stations in the cut torus and staggered reflection signs. -/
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


abbrev Strip (a : Fin n) (d : ℕ) := Row d (Crystal.Slice a d × Bool × Orb)
def stage (x : Grid n d) : Station (Sites n d) := fun i => atMol (x,i)

variable (a : Fin n) (b : Cycle d)

def desk (x : Half a d) : Station (Strip a d) :=
  fun i => ⟨fun j => (x.1,x.2,i,j),fun _ _ h => by simpa using h⟩

def plan : Strip a d ⊕ Strip a d ≃ Sites n d :=
  (layout a (Bool × Orb) b).trans (Equiv.prodAssoc _ _ _).symm

def colors (a : Fin n) (d : ℕ) := alternate d (Crystal.stripe (d:=d) a (Bool × Orb))
def tint (x : Half a d) := (-1:ℝ)^x.1.val * Crystal.s a x.2

def foldMap := Mirror.port (plan a b) (colors a d)
def sendL := Mirror.left (plan a b) (colors a d)
def sendR := Mirror.right (plan a b) (colors a d)

theorem docking_desk (u : Bool) (x : Half a d) :
    docking (plan a b) u (desk a x) = stage (cells a b u x) := by cases u <;> rfl

theorem land_desk (u : Bool) (x : Half a d) (i : Bool) :
    land (plan a b) u (desk a x i) = stage (cells a b u x) i := by cases u <;> rfl

theorem common (x : Half a d) (i j) : (colors a d).val (desk a x i j) = tint a x := rfl
theorem tint_sq (x : Half a d) : tint a x * tint a x = 1 :=
  (colors a d).sq (desk a x false 0)

theorem isolated (x : Half a d) (i j : Orb) : desk a x false i ≠ desk a x true j := by
  intro h
  exact Bool.false_ne_true (congrArg (fun z : Strip a d => z.2.2.1) h)

theorem disjoint_desk {x y : Half a d} (h : x ≠ y) (s t : Bool) (i j : Orb) :
    desk a x s i ≠ desk a y t j := by
  intro he
  exact h (congrArg (fun z : Strip a d => (z.1,z.2.1)) he)

theorem perpendicular (x : Half a d) (i : Trans a) :
    -(tint a x * tint a (x.1,Crystal.step i x.2)) * direction i.val (cells a b false x) =
      direction i.val (cells a b true x) := by
  rw [tint,tint,mul_mul_mul_comm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  exact flip_link a b _ _ _

theorem parallel_sign (j : Fin d) (t : Crystal.Slice a d) :
    -(tint a (j.castSucc,t) * tint a (j.succ,t)) = 1 := by
  simp only [tint,Fin.val_succ,Fin.val_castSucc]
  rw [mul_mul_mul_comm,s_sq,mul_one,pow_succ,mul_neg_one,mul_neg,← mul_pow]
  simp

end Fold


end Dimer
end Mol
end Plaquette
