module

public import Plaquette.MolTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Control of charge-carrying words for the two-orientation molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable [Nonempty J]

theorem Range.next_key (h : Range t q w r γ) (hx : ‖X‖ ≤ 1) (c d : Bool) (n : ℕ) :
    |measure J t q γ (X*key J d^n*group J c (Crown.ladder d)) -
       measure J t q γ (X*key J d^(n+1))| ≤ 4*delay (pop J) := by
  have hh := right_test (legal J t q γ) (X:=X*key J d^n)
    (by simpa using product_le hx (key_size J d n)) (a:=1) (Y:=key J d)
    (B:=group J c (Crown.ladder d)) (ε:=width (pop J)) (by rw [one_smul];exact h.ladder J c d)
  rw [pow_succ,← Matrix.mul_assoc X (key J d^n),← one_mul (measure _ _ _ _ (_*_ *key J d))]
  exact hh.trans (by unfold delay;linarith [width_nn (pop J),one_div_pos.mpr (pop_pos J)])

theorem Range.prev_key (h : Range t q w r γ) (hx : ‖X‖ ≤ 1) (c d : Bool) (n : ℕ) :
    |measure J t q γ (X*key J (!d)^(n+1)*group J c (Crown.ladder d)) -
      r^2*measure J t q γ (X*key J (!d)^n)| ≤ 4*delay (pop J) := by
  have hh := right_test (legal J t q γ)
    (X:=X*key J (!d)^n) (by simpa using product_le hx (key_size J (!d) n))
    (h.cancel J c d)
  rw [pow_succ,← Matrix.mul_assoc X,Matrix.mul_assoc (X*_)]
  rwa [mul_one] at hh

end Twins
end Crown
end Plaquette
