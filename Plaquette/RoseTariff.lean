module

public import Plaquette.RoseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bound for general linear combinations of alternating pair products. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {V : Planes I d} {B w : ℝ}


def Cost (h : Test φ V B w) (X : Insert I) (r : ℝ) :=
  0 ≤ r ∧ ∀ (f : Form I) (C : ℝ), 0 ≤ C →
    (∀ {x y p q}, h.weighs x p → h.weighs y q → |f (wedge x y)| ≤ C*(p*q)) →
      |f X| ≤ C*r

variable {h : Test φ V B w} {X Y : Insert I} {p q : ℝ}

theorem Cost.weaken (hx : Cost h X p) (hp : p ≤ q) : Cost h X q :=
  ⟨hx.1.trans hp,fun f C hc hu => (hx.2 f C hc hu).trans (mul_le_mul_of_nonneg_left hp hc)⟩

theorem Cost.pair {x y : Pair I} (hx : h.weighs x p) (hy : h.weighs y q) :
    Cost h (wedge x y) (p*q) :=
  ⟨mul_nonneg (h.positive hx) (h.positive hy),fun _ _ _ hf => hf hx hy⟩

theorem Cost.add (hx : Cost h X p) (hy : Cost h Y q) : Cost h (X + Y) (p+q) := by
  refine ⟨add_nonneg hx.1 hy.1,fun f C hc hu => ?_⟩
  rw [map_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hx.2 f C hc hu) (hy.2 f C hc hu))

theorem Cost.neg (hx : Cost h X p) : Cost h (-X) p := by
  refine ⟨hx.1,fun f C hc hu => ?_⟩
  rw [map_neg,abs_neg]
  exact hx.2 f C hc hu

theorem Cost.sum {J : Type} {s : Finset J} {A : J → Insert I}
    (ha : ∀ i ∈ s, Cost h (A i) p) (hp : 0 ≤ p) :
    Cost h (∑ i ∈ s, A i) (s.card*p) := by
  refine ⟨by positivity,fun f C hc hu => ?_⟩
  rw [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => (ha i hi).2 f C hc hu).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]

end Rose
end Surface
end Plaquette
