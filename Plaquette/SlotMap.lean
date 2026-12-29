module

public import Plaquette.PairTrace
public import Plaquette.ClSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The finite tag table as a normed space. The limit uses one linear generator per time interval. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


namespace Slot
variable (T : Slot κ ι) (o : ι → ℕ)

omit [DecidableEq κ] [Fintype ι] in
theorem additive (X Y : PairTable κ ι) :
    T.apply o (X+Y) = T.apply o X + T.apply o Y := by
  funext s t
  simp only [apply,Pi.add_apply,mul_add,smul_add,sum_add_distrib]
  abel

omit [DecidableEq κ] [Fintype ι] in
theorem scaling (r : ℝ) (X : PairTable κ ι) :
    T.apply o (r • X) = r • T.apply o X := by
  funext s t
  simp only [apply,Pi.smul_apply,Matrix.mul_smul,smul_comm r,smul_add,Finset.smul_sum]

def operator : PairTable κ ι →L[ℝ] PairTable κ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := T.apply o
      map_add' := T.additive o
      map_smul' := T.scaling o }

omit [DecidableEq κ] in
theorem op_eq (X : PairTable κ ι) : T.operator o X = T.apply o X := rfl

def poly (r : ℝ) (B : Slot κ ι) : Slot κ ι where
  base := 1 + r • T.base + r^2 • B.base
  L i := r • T.L i + r^2 • B.L i
  R i := r • T.R i + r^2 • B.R i
  LR i j := r • T.LR i j + r^2 • B.LR i j

theorem poly_op (r : ℝ) (B : Slot κ ι) :
    (T.poly r B).operator o = approx (T.operator o) (B.operator o) r := by
  apply ContinuousLinearMap.ext
  intro X
  simp only [approx]
  change (T.poly r B).apply o X = X + r • T.apply o X + r^2 • B.apply o X
  funext s t
  simp only [apply,poly,add_mul,one_mul,Matrix.smul_mul,Pi.add_apply,Pi.smul_apply,
    smul_add,Finset.smul_sum,sum_add_distrib,smul_comm r,smul_comm (r^2)]
  abel

end Slot

end Surface
end Plaquette
