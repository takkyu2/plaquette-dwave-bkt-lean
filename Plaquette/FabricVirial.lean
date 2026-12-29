module

public import Plaquette.FabricMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The complete weighted second moment is the exchange form up to a prescribed error per edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

namespace Transfer
variable {G} (F : G.Transfer)

variable [Fintype I]

omit [Fintype I] in
theorem moment_price {g a b c d z : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ))
    (ha : |a| ≤ 800*(10000000*g)^2 + 8*10^(-30:ℤ)*(10000000*g))
    (hb : |b| ≤ 800000000*(10000000*g) + 2000000*10^(-30:ℤ))
    (hc : |c+z| ≤ 300000000*(10000000*g) + 4000000*10^(-30:ℤ))
    (hd : |d| ≤ 10^15) :
    |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤ 10^(-20:ℤ)*g^2 := by
  have He : |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤
      g*|a| + g^2*(|b|+|c+z|) + g^3*|d| := by
    rw [show g*a - g^2*(b+c) + g^3*d - g^2*z = g*a - g^2*(b+(c+z)) + g^3*d by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul (g^2),abs_of_nonneg hg,abs_of_nonneg (sq_nonneg g)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ g^3)]
  norm_num at hi ha hb hc ⊢
  refine He.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ha hg,
    mul_le_mul_of_nonneg_left (add_le_add hb hc) (sq_nonneg g),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ g^3),
    mul_le_mul_of_nonneg_left hi (sq_nonneg g),sq_nonneg g]

omit [Fintype I] in
theorem true_remainder :
    (∑ e, F.hop e) - (∑ e, F.residualBond e) = G.paid := by
  simp only [residualBond,diff,sum_add_distrib,sum_sub_distrib]
  change _ - (G.remainder + (_ - G.hopping)) = _
  rw [G.rem_eq]
  abel

theorem probe_law (p : I → ℝ) (g : ℝ) :
    double (F.total g) (G.probe p g) =
      g • lie (G.pole p) (lie (∑ e, F.residualBond e) (G.pole p)) -
      g^2 • (lie (G.bend p) (lie (∑ e, F.residualBond e) (G.pole p)) +
        lie (G.pole p) (lie (∑ e, F.hop e) (G.bend p))) +
      g^3 • lie (G.bend p) (lie (∑ e, F.hop e) (G.bend p)) := by
  have he : lie G.initial (G.bend p) =
      lie ((∑ e, F.hop e)-(∑ e, F.residualBond e)) (G.pole p) := by
    rw [F.true_remainder]
    simpa only [bend,sub_sub_cancel] using
      (first_correct (T:=G.hopping) (G.initial_pole p) G.cancel)
  exact double_change (G.initial_pole p) he g

variable [DecidableEq E] {p : I → ℝ} {μ : Sq κ →ₗ[ℝ] ℝ} {g : ℝ}

theorem virial (h : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ))
    (hc : G.Cold μ (10000000*g)) (hp : ∀ i, |p i| ≤ 1) :
    |μ (double (F.total g) (G.probe p g)) - g^2 * ∑ e, μ (G.cost p e)| ≤
      (Fintype.card E:ℝ)*(10^(-20:ℤ)*g^2) := by
  have hu : 0 ≤ 10000000*g := by positivity
  have he (e : E) := moment_price hg hi (F.linear h hu hc hp e) (F.mixed h hu hc hp e)
    (F.matching h hu hc hp e) ((h.bound _).trans (F.cubic hp e))
  have ht : lie (∑ e, F.hop e) (G.bend p) = ∑ e, lie (∑ f, F.hop f) (G.pushEdge p e) := by
    rw [G.bend_sum,lie_last]
  rw [F.probe_law]
  simp only [lie_first (G.pole p) (univ : Finset E) F.residualBond,ht,lie_last,
    map_add,map_sub,map_smul,smul_eq_mul,map_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => he e).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul]))


end Transfer

end Fabric
end Mol
end Plaquette
