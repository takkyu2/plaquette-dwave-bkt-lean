module

public import Plaquette.Graft
public import Plaquette.Vicinity
public import Plaquette.Cooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Isolating an arbitrary word in one square during a finite time segment. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time

def rest (g : ℝ) (i : I) := G.ham g - (G.site i).H - G.incident g i

omit [Fintype I] [DecidableEq E] in
theorem incident_norm {g : ℝ} (hg : 0 ≤ g) (i : I) : ‖G.incident g i‖ ≤ 1120*g := by
  rw [incident,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
  have hh := (norm_sum_le _ _).trans (sum_le_sum (s := G.starAt i) (fun e _ => G.T_norm e))
  rw [sum_const,nsmul_eq_mul] at hh
  have he : ((G.starAt i).card:ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  exact (mul_le_mul_of_nonneg_left hh hg).trans (by linarith only [mul_le_mul_of_nonneg_left he hg])

open scoped Matrix.Norms.Operator in
omit [Fintype I] [DecidableEq E] in
theorem site_heat (i : I) (t : ℝ) :
    (G.site i).atSite (heat exactH t) = heat (G.site i).H t := by
  have he := map_exp (G.site i).atSite
    (G.site i).atSite.toLinearMap.continuous_of_finiteDimensional ((-t) • exactH)
  rw [map_smul] at he
  exact he

structure Isolated (g : ℝ) (i : I) (t a : ℝ) (X : Sq κ) (U : Op Orb) : Prop where
  comparison : Splice (G.ham g) (1120*g) t a X (heat (G.rest g i) t * (G.site i).atSite U)
  norm : ‖(G.site i).atSite U‖ ≤ a

namespace Isolated
variable {G} {g t s a b : ℝ} {i : I} {X Y : Sq κ} {U V : Op Orb}

omit [DecidableEq E] in
theorem mono (hx : G.Isolated g i t a X U) (hab : a ≤ b) (hd : 0 ≤ t * (1120*g)) :
    G.Isolated g i t b X U := by
  refine ⟨⟨hx.comparison.exactCost.mono hab,hx.comparison.error.mono ?_⟩,hx.norm.trans hab⟩
  exact mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd))

theorem times (hx : G.Isolated g i t a X U) (hy : G.Isolated g i s b Y V) :
    G.Isolated g i (t+s) (a*b) (X*Y) (U*V) := by
  constructor
  · have he : Commute (G.rest g i) ((G.site i).atSite U) := G.incident_off _ _ _
    have hh : Commute (heat (G.rest g i) s) ((G.site i).atSite U) := (he.smul_left (-s)).exp_left
    rw [map_mul,heat_add,Matrix.mul_assoc,← Matrix.mul_assoc (heat (G.rest g i) s),
      hh.eq,Matrix.mul_assoc _ (heat _ s),← Matrix.mul_assoc]
    exact hx.comparison.times hy.comparison
  · rw [map_mul]
    exact product_le hx.norm hy.norm

omit [DecidableEq E] in
theorem scale (hx : G.Isolated g i t a X U) (r : ℝ) :
    G.Isolated g i t (|r| * a) (r • X) (r • U) := by
  constructor
  · rw [map_smul,Matrix.mul_smul]
    exact hx.comparison.scale r
  · rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx.norm (abs_nonneg _)

omit [DecidableEq E] in
theorem plus (hx : G.Isolated g i t a X U) (hy : G.Isolated g i t b Y V) :
    G.Isolated g i t (a+b) (X+Y) (U+V) := by
  constructor
  · rw [map_add,mul_add]
    exact hx.comparison.add hy.comparison
  · rw [map_add]
    exact plus_cap hx.norm hy.norm

omit [DecidableEq E] in
theorem many {ι : Type} {F : ι → Sq κ} {W : ι → Op Orb} {cost : ι → ℝ} {u : Finset ι}
    (h : ∀ j ∈ u, G.Isolated g i t (cost j) (F j) (W j)) :
    G.Isolated g i t (∑ j ∈ u, cost j) (∑ j ∈ u, F j) (∑ j ∈ u, W j) := by
  constructor
  · rw [map_sum,Finset.mul_sum]
    exact Splice.many fun j hj => (h j hj).comparison
  · rw [map_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => (h j hj).norm)

variable [Nonempty κ]

omit [DecidableEq E] in
theorem mark (G : Net κ I E) (g : ℝ) (i : I) (hu : ‖(G.site i).atSite U‖ ≤ a) :
    G.Isolated g i 0 a ((G.site i).atSite U) U := by
  refine ⟨?_,hu⟩
  rw [heat_zero,one_mul]
  exact Splice.mark _ _ hu

theorem free (G : Net κ I E) (i : I) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    G.Isolated g i t 1 (heat (G.ham g) t) (heat exactH t) := by
  constructor
  · have hh := Splice.flow (G.ham g) ht (G.incident_norm hg i)
    rw [G.site_heat,← heat_shift (show Commute (G.rest g i) (G.site i).H from
      G.incident_off g i _),rest,show G.ham g - (G.site i).H - G.incident g i +
        (G.site i).H = G.ham g - G.incident g i by abel]
    exact hh
  · rw [G.site_heat]; exact single_norm _ ht

theorem replace (hx : G.Isolated g i t 1 X U) (hy : G.Isolated g i t 1 Y V)
    (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (ht : 0 ≤ t) (hu : t ≤ 80)
    (he : sieve*U*sieve = sieve*V*sieve) :
    Estimate (G.ham g) (2048+t+2048) (1/10^10)
      (heat (G.ham g) 2048 * X * heat (G.ham g) 2048 -
       heat (G.ham g) 2048 * Y * heat (G.ham g) 2048) := by
  have hk : ‖G.ham g-(G.rest g i+(G.site i).H)‖ ≤ 1120*g := by
    rw [show G.ham g-(G.rest g i+(G.site i).H)=G.incident g i by unfold rest; abel]
    exact G.incident_norm hg i
  have hh := congrArg (G.site i).atSite he
  simp only [map_mul] at hh
  exact (window (G.site i) (G.incident_off g i) hk (by norm_num : (0:ℝ) ≤ 2048) ht
    hx.comparison hy.comparison (G.incident_off g i U) (G.incident_off g i V)
    hx.norm hy.norm hh).mono (window_price hε hu ht)

end Isolated


end Net
end Lattice
end Plaquette
