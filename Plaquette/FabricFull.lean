module

public import Plaquette.FabricOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Small changes of single-electron transfer, including the complementary orbitals. The Gibbs law uses every term. -/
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

structure Transfer where
  hop : E → Sq κ
  symm : ∀ e, (hop e).IsSymm
  rows : ∀ e, Bound (hop e) 100
  near : ∀ e, G.On (G.ends e) (hop e)
  clear : ∀ e, G.gate (G.left e) * hop e * G.gate (G.left e) = 0
  small : ∀ e, ‖hop e - G.T e‖ ≤ 10^(-30:ℤ)
  localize : ∀ e {B : Sq κ}, (∀ j ∈ G.ends e, ∀ A, Commute ((G.site j).atSite A) B) →
    Commute (hop e) B

namespace Transfer
variable {G} (F : G.Transfer)

def diff (e : E) := F.hop e - G.T e
def incident (g : ℝ) (i : I) := g • ∑ e ∈ G.starAt i, F.hop e

theorem incident_cost {g : ℝ} (hg : 0 ≤ g) (i : I) :
    Bound (F.incident g i) (7000*g) := by
  apply ((Bound.sum (d := G.starAt i) (b := fun _ => 100) (fun e _ => F.rows e)).smul g).mono
  rw [sum_const,nsmul_eq_mul,abs_of_nonneg hg]
  have nh : ((G.starAt i).card:ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  linarith only [mul_le_mul_of_nonneg_left nh hg]

theorem diff_clear (e : E) :
    G.gate (G.left e) * F.diff e * G.gate (G.left e) = 0 := by
  rw [diff,Matrix.mul_sub,Matrix.sub_mul,F.clear,G.clear_left,sub_zero]

theorem diff_on (e : E) : G.On (G.ends e) (F.diff e) :=
  (F.near e).minus (G.on_T e)

theorem diff_comm {B : Sq κ} {U : Finset I} (h : G.On U B) {e : E} (he : e ∉ G.touch U) :
    Commute (F.diff e) B := by
  apply Commute.sub_left _ (h.block he).1
  apply F.localize
  intro j hj
  rcases (G.at_end _ _).mp hj with rfl|rfl
  · exact h _ (fun t => he ((G.in_touch ..).mpr (Or.inl t)))
  · exact h _ (fun t => he ((G.in_touch ..).mpr (Or.inr t)))

variable [Fintype I]
def total (g : ℝ) := G.initial + g • ∑ e, F.hop e
def avg (g β : ℝ) := Gibbs.avg ((-β) • F.total g)

theorem total_eq (g : ℝ) : F.total g = G.ham g + g • ∑ e, F.diff e := by
  rw [total,ham,hopping,diff_sum]
  module
  where
    diff_sum : ∑ e, F.diff e = (∑ e, F.hop e) - ∑ e, G.T e := sum_sub_distrib F.hop G.T

theorem total_sym (g : ℝ) : (F.total g).IsSymm := by
  apply G.initial_sym.add
  apply IsSymm.smul
  rw [IsSymm,transpose_sum]
  exact sum_congr rfl fun e _ => (F.symm e).eq

theorem law [Nonempty κ] (g β : ℝ) : Law (F.avg g β) :=
  gibbs_law ((F.total_sym g).smul _)

variable [DecidableEq E]

theorem incident_off (g : ℝ) (i : I) (A : Op Orb) :
    Commute (F.total g - G.localH i - F.incident g i) ((G.site i).atSite A) := by
  have he : F.total g - G.localH i - F.incident g i =
      ∑ j ∈ univ.erase i, G.localH j + g • ∑ e ∈ univ \ G.starAt i, F.hop e := by
    rw [sum_erase_eq_sub (mem_univ _),sum_sdiff_eq_sub (subset_univ _),total,initial,incident,
      smul_sub]
    abel
  rw [he]
  apply Commute.add_left
  · exact Commute.sum_left _ _ _ fun j hj =>
      (G.outside (mem_erase.mp hj).1).left (Duo.base_pass ..) _
  · apply Commute.smul_left
    exact Commute.sum_left _ _ _ fun e he =>
      (F.near e i (mt (G.in_star _ _).mpr (mem_sdiff.mp he).2) A).symm

end Transfer

end Fabric
end Mol
end Plaquette
