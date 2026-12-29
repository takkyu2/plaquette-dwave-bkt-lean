module

public import Plaquette.MixedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Locality estimate through cubic order. The corrected operator
is defined by a polynomial and the cost is computed in the actual state. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


theorem price_sum {g a b c d z : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (ha : |a| ≤ 1800000*(200000*g)^2) (hb : |b| ≤ 16000000000000*(200000*g))
    (hc : |c+z| ≤ 2700000000000*(200000*g)) (hd : |d| ≤ 180000000000000000) :
    |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤ 4*g^2 := by
  have He : |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤
      g*|a| + g^2*(|b|+|c+z|) + g^3*|d| := by
    rw [show g*a - g^2*(b+c) + g^3*d - g^2*z = g*a - g^2*(b+(c+z)) + g^3*d by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul (g^2),abs_of_nonneg hg,abs_of_nonneg (sq_nonneg g)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ g^3)]
  norm_num at hi
  refine He.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ha hg,
    mul_le_mul_of_nonneg_left (add_le_add hb hc) (sq_nonneg g),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ g^3),
    mul_le_mul_of_nonneg_left hi (sq_nonneg g),sq_nonneg g]

namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


variable {s : Finset I} {μ : Sq κ →ₗ[ℝ] ℝ} {g : ℝ}

theorem mixed_virial {t : Finset I} (h : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hc : G.Cold μ (200000*g)) (hs : s.card ≤ 64) (ht : t.card ≤ 64) :
    |μ (lie (G.probe t g) (lie (G.ham g) (G.probe s g))) - g^2 * ∑ e, μ (G.coCost s t e)| ≤ 4*g^2 := by
  simp only [G.probe_law,map_add,map_sub,map_smul,smul_eq_mul]
  exact price_sum hg hi (G.first_part (t := t) h hc hs) (G.mixed_part h (by positivity) hc hs ht)
    (G.matching_sum h (by positivity) hc ht hs) ((h.bound _).trans (G.cubic_cost hs ht))

theorem virial (h : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hc : G.Cold μ (200000*g)) (hs : s.card ≤ 64) :
    |μ (double (G.ham g) (G.probe s g)) - g^2 * ∑ e, μ (G.cost s e)| ≤ 4*g^2 :=
  G.mixed_virial h hg hi hc hs hs

end Net
end Lattice
end Plaquette
