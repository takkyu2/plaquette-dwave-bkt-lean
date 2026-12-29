module

public import Plaquette.PrismFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Only three numbers survive per orientation and spectral weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def table (r a f m n : Bool) (D : Reading) :=
  if a = m ∧ f = n then if a = f then aligned r D else opposed r D
  else if a = n ∧ f = m then tunnel r D else 0

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    {W : Op Orb} (w : FunctionOf (energy (h U d μ t α) E) W)
include u w
variable (r a f m n : Bool)

theorem diagonal_three :
    cost x y r a f a f W = (if a = f then aligned r else opposed r) (read x y W) := by
  rw [diagonal_cost u w]
  cases a <;> cases f <;> cases r <;>
    norm_num [Fintype.sum_bool,orbitalAt,diag,opposed,aligned] <;> ring

theorem crossing_three :
    cost x y r true false false true W = tunnel r (read x y W) := by
  rw [crossing_cost u w]
  cases r <;> norm_num [Fintype.sum_bool,orbitalAt,tunnel] <;> ring

theorem three :
    cost x y r a f m n W = table r a f m n (read x y W) := by
  cases a <;> cases f <;> cases m <;> cases n <;>
    simp [table,diagonal_three u w,reverse_cost w,crossing_three u w]
  all_goals apply charge_cost u w; norm_num [mass]

end Prism

end Seven
end Plaquette
