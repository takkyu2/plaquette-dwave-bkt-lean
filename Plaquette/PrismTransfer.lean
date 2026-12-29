module

public import Plaquette.PrismHop
public import Plaquette.PrismQuant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Microscopic two-molecule hopping, orthogonal excited-space inverse, and the transverse and longitudinal second-order exchange coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def T (r : Bool) (X : Op Orb) := ∑ j, ∑ b, hopPair j (orbitalAt r j) b X

theorem T_adj (r : Bool) (X Y : Op Orb) : br (T r X) Y = br X (T r Y) := by
  simp only [T,br_sum,sum_br,hop_pair_sym]

def pairLow (x y : Vec) (a f : Bool) := vecMulVec (low x y a) (low x y f)

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)

include u in
theorem even_low (a : Bool) : string *ᵥ low x y a = low x y a := by
  cases a
  · have k := string_at (n:=6) (z:=x) (by norm_num;exact u.six.charge)
    norm_num at k
    exact k
  · have k := string_at (n:=8) (z:=y) (by norm_num;exact u.eight.charge)
    norm_num at k
    exact k

include u in
theorem T_action (r a f : Bool) : T r (pairLow x y a f) = emit x y r a f := by
  unfold T
  conv_rhs => rw [emit,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (f := fun c b => bitPair x y r a f c j b)]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool,pairLow,hop_pair_even _ _ _ _ _ (even_low u a),add_comm]
  rfl

def stateMatrix (P : Couplings) (b : ℝ) (r a f m n : Bool) :=
  (if a = m ∧ f = n then b + ε a * ε f * P.Zw r / 4 else 0) -
  (if a = n ∧ f = m ∧ a ≠ f then P.Jw r / 2 else 0)

def offsetCost {K : Op Orb} (p : Clean K) (x y : Vec) (r : Bool) :=
  -(baseline p x y r false + baseline p x y r true) / 2

variable {P : Couplings}
theorem exchange_matrix (hx : ∀ r, P.Jw r = planar (clean_of u) x y r)
    (hz : ∀ r, P.Zw r = vertical (clean_of u) x y r) (r a f m n : Bool) :
    -weave (clean_of u) x y r a f m n =
      stateMatrix P (offsetCost (clean_of u) x y r) r a f m n := by
  rw [exact_table u,stateMatrix,hx,hz,vertical,offsetCost]
  cases a <;> cases f <;> cases m <;> cases n <;> norm_num [ε] <;> ring

theorem inverse_on (r a f : Bool) :
    joint (energy (h U d μ t α) E) (green (clean_of u).symm (T r (pairLow x y a f))) =
      T r (pairLow x y a f) := by
  rw [T_action u]
  exact (high u r a f).solve (by norm_num)

theorem projected (hx : ∀ r, P.Jw r = planar (clean_of u) x y r)
    (hz : ∀ r, P.Zw r = vertical (clean_of u) x y r) (r a f m n : Bool) :
    -br (pairLow x y a f) (T r (green (clean_of u).symm (T r (pairLow x y m n)))) =
      stateMatrix P (offsetCost (clean_of u) x y r) r a f m n := by
  rw [←T_adj,T_action u,T_action u]
  exact exchange_matrix u hx hz r a f m n

end Prism

end Seven
end Plaquette
