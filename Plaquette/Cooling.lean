module

public import Plaquette.SparseOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform one-square excitation bound in the full Gibbs state.
The estimate allows the inverse temperature to grow without bound. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def incident (g : ℝ) (i : I) := g • ∑ e ∈ G.starAt i, G.T e

theorem incident_cost {g : ℝ} (hg : 0 ≤ g) (i : I) :
    Bound (G.incident g i) (1120*g) := by
  have he (e : E) : Bound (G.T e) 16 := by
    have hx := (G.schur e).smul (G.sign e)
    rw [G.sign_abs,one_mul] at hx
    exact hx
  apply ((Bound.sum (d := G.starAt i) (b := fun _ => 16) (fun e _ => he e)).smul g).mono
  rw [sum_const,nsmul_eq_mul,abs_of_nonneg hg]
  have nh : ((G.starAt i).card:ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  linarith only [mul_le_mul_of_nonneg_left nh hg]

variable [Fintype I] [DecidableEq E]

theorem incident_off (g : ℝ) (i : I) (A : Op Orb) :
    Commute (G.ham g - (G.site i).H - G.incident g i) ((G.site i).atSite A) := by
  have he : G.ham g - (G.site i).H - G.incident g i =
      ∑ j ∈ univ.erase i, (G.site j).H + g • ∑ e ∈ univ \ G.starAt i, G.T e := by
    rw [sum_erase_eq_sub (mem_univ _),sum_sdiff_eq_sub (subset_univ _),ham,initial,incident,
      hopping,smul_sub]
    abel
  rw [he]
  apply Commute.add_left
  · exact Commute.sum_left _ _ _ fun j hj =>
      (G.outside (mem_erase.mp hj).1).left H_even _
  · apply Commute.smul_left
    exact Commute.sum_left _ _ _ fun e he =>
      (G.on_T e i (mt (G.in_star _ _).mpr (mem_sdiff.mp he).2) A).symm

def avg (g β : ℝ) := Gibbs.avg ((-β) • G.ham g)

omit [DecidableEq E] in
theorem law [Nonempty κ] (g β : ℝ) : Law (G.avg g β) :=
  gibbs_law ((G.ham_sym g).smul _)

theorem charge_tail [Nonempty κ] {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) (i : I) :
    β * edgeGap * G.avg g β (G.site i).Q ≤
      16*β*(1120*g)^2/edgeGap + 1024*Real.exp (-(β*edgeGap/2)) := by
  have ht := Gibbs.leakage (G.ham_sym g) hb.le (G.site i).Q_proj (G.site i).drop_sum
    (G.site i).drop_zero (fun _ => G.incident_off g i _) (G.site i).high_H
    (G.incident_cost hg i) (by positivity) (by norm_num [edgeGap]) (G.site i).gap
  have hh : (Fintype.card (Fock Orb) : ℝ) = 256 := by norm_num [Fock,Orb]
  rw [hh,show (4:ℝ)*256 = 1024 by norm_num] at ht
  exact ht

theorem cold [Nonempty κ] {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    G.Cold (G.avg g β) (200000*g) := by
  intro i
  have ht := G.charge_tail hg hb i
  have he : Real.exp (-(β*edgeGap/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold edgeGap; positivity))
  apply le_of_mul_le_mul_left _ (show 0 < β * edgeGap by unfold edgeGap; positivity)
  refine ht.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1024))).trans ?_
  norm_num [edgeGap]
  linarith only [hc]

end Net
end Lattice
end Plaquette
