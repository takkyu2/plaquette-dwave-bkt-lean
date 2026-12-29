module

public import Plaquette.SquareFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The discrete Laplacian and all its spectral multipliers are invariant in the signed frame. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


open Matrix
namespace Frame
variable (e : Frame n)

def reindexOp : Height.Op n := Matrix.of fun x y => if e.site x = y then 1 else 0

theorem reindex_apply (f : Face n) (x : Site n) :
    (e.reindexOp *ᵥ f) x = f (e.site x) := by
  simp [reindexOp,mulVec,dotProduct]

theorem intertwine (f : Face n) (x : Site n) :
    (lap n *ᵥ (e.reindexOp *ᵥ f)) x = (e.reindexOp *ᵥ (lap n *ᵥ f)) x := by
  rw [e.reindex_apply,lap_at,lap_at,← Equiv.sum_comp e.dir (fun i =>
    2*f (e.site x) - f (e.site x+step i) - f (e.site x-step i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [reindex_apply,forward,backward]
  cases e.rev i <;> simp [signed,← sub_eq_add_neg]
  ring

theorem comm : Commute (lap n) e.reindexOp := by
  change lap n * e.reindexOp = e.reindexOp * lap n
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact funext (e.intertwine _)

def Keeps (C : Height.Op n) := ∀ x y, C (e.site x) (e.site y) = C x y

theorem kernel_invariant (p : ℝ → ℝ) : e.Keeps (kernel n p) := by
  have h := (multiplier_comm e.comm p).eq
  intro x y
  have hu := congrFun (congrFun h x) (e.site y)
  simpa [Matrix.mul_apply,reindexOp,e.site.injective.eq_iff] using hu.symm

theorem keeps_reg (j : ℕ) : e.Keeps (reg n j) := e.kernel_invariant _

theorem keeps_part (j k : ℕ) : e.Keeps (part n j k) :=
  fun x y => congrArg₂ (· - ·) (e.keeps_reg k x y) (e.keeps_reg j x y)

theorem keeps_stock (j : ℕ) : e.Keeps (stock n j) :=
  fun x y => congrArg₂ (· - ·) (e.kernel_invariant (fun z => z⁻¹) x y) (e.keeps_reg j x y)

end Frame

end Coarse
end Plaquette
