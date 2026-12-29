module

public import Plaquette.SquareSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The reflected electronic pair has opposite signs in the two real channels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

def other (i : Index X M m) : Index X M m :=
  (i.1,i.2.1,i.2.2.1.rev,!i.2.2.2.1,i.2.2.2.2)

omit [Fintype X] [DecidableEq X] in
theorem twice : Function.Involutive (other (X:=X) (M:=M) (m:=m)) := by
  rintro ⟨x,k,i,q,r⟩
  simp [other]

theorem op_flip (i : ι) (q : Bool) : (modeOp q i)ᵀ = modeOp (!q) i := by
  cases q <;> simp [modeOp]

omit [Fintype X] [DecidableEq X] in
theorem turn (σ : X → Fin M → Orb → ι) (i : Index X M m) :
    Tide.back rev (code σ i) = code σ (other i) := by
  rcases i with ⟨x,k,j,q,r⟩
  funext b z
  cases z with
  | none => simp [Tide.back,rev,code,other,track]
  | some u =>
    have he : u.rev = j ↔ u = j.rev := Fin.rev_involutive.eq_iff
    simp only [Tide.back,rev,code,other,track,Option.map_some,Option.some.injEq,he]
    split <;> simp [stripe_eq,transpose_sub,op_flip]

omit [DecidableEq X] in
theorem parity (σ : X → Fin M → Orb → ι) (m : ℕ) (f : X → ℝ) (b : Bool) :
    Tide.Parity rev (code σ) (Rose.line (probe M m) f b) (if b then 1 else -1) := by
  intro y _
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv twice.toPerm _ _ fun i => ?_
  change _ = _ • (Rose.line (probe M m) f b (other i) • y (code σ (other i)))
  rw [turn,smul_smul]
  rcases i with ⟨x,k,j,q,r⟩
  congr 1
  cases b <;> cases q <;> simp [Rose.line,probe,other,Local.polarity,div_eq_mul_inv]

end SquareBlock
end Surface
end Plaquette
