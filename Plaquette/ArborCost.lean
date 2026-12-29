module

public import Plaquette.ArborSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The cost of a free boundary is proportional to its size in the positive angular representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

open Cable

def Costed (a : ℝ) (F : Errors n) :=
  Inputs F ∧ Seed.Coat.budget a (coat a F) ∧ EvenAt F

def rentSum (a : ℝ) := 2 * rent a + 2 * |∑' k, base a k|

theorem rentSum_pos (a : ℝ) : 0 < rentSum a := by
  have := rent_pos a
  unfold rentSum
  positivity

def Bright (a : ℝ) (N : ℕ) := ∀ t, (rent a)⁻¹ ≤ (kernel a N t).re
theorem Bright.pos (h : Bright a N) (t : ℝ) : 0 < (kernel a N t).re :=
  (inv_pos.mpr (rent_pos a)).trans_le (h t)

theorem normalize_at (hr : EvenAt F) (hn : Bright a N) (θ : Bond n → ℝ) (hA : A ⊆ S) :
    polynomial F θ N A * (∏ e ∈ S \ A, kernel a N (θ e)) =
      (↑(Angular.reduced F θ a N A * ∏ e ∈ S, (kernel a N (θ e)).re):ℂ) := by
  rw [Angular.reduced,← prod_sdiff hA (f:=fun e => (kernel a N (θ e)).re),
    mul_comm (∏ e ∈ S \ A, (kernel a N (θ e)).re),
    prod_inv_distrib,mul_assoc,inv_mul_cancel_left₀ (prod_pos (fun e _ => hn.pos (θ e))).ne',
    Complex.ofReal_mul,Complex.ofReal_prod,← hr.real]
  exact congrArg (_*·) (prod_congr rfl fun e _ => kernel_real ..)

theorem Costed.as_product (h : Costed a F) (hn : Bright a N) (θ : Bond n → ℝ) (S : Part n) :
    (polynomial F θ N S).re =
      total (Angular.reduced (coat a F) θ a N) S * ∏ e ∈ S, (kernel a N (θ e)).re := by
  have he : polynomial F θ N S =
      (↑(total (Angular.reduced (coat a F) θ a N) S * ∏ e ∈ S, (kernel a N (θ e)).re):ℂ) := by
    rw [expansion a F,Polymer.total,sum_mul,Complex.ofReal_sum]
    exact sum_congr rfl fun _ hA => normalize_at (even_coat h.2.2 _) hn θ (mem_powerset.mp hA)
  rw [he,Complex.ofReal_re]

theorem Costed.pos (h : Costed a F) (ha : Big a) (hn : Bright a N) (θ : Bond n → ℝ)
    (S : Part n) : 0 < (polynomial F θ N S).re := by
  rw [h.as_product hn]
  have hp := gentle ha (coat_input _ h.1) h.2.1 (even_coat h.2.2 _) hn θ
  exact mul_pos (hp.safe _).1 (prod_pos fun _ _ => hn.pos _)

end Arbor
end Plaquette
