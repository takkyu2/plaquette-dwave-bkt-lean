module

public import Plaquette.DimerFilter
public import Plaquette.TimeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The electronic cost of any isotropic family after division by the microscopic exchange scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)

def rate (g : ℝ) := A.unit*g^2
def test (g : ℝ) (v : Grid n d → ℝ) := A.net.probe (flatten v) g

theorem rate_pos {g : ℝ} (hg : 0 < g) : 0 < A.rate g :=
  mul_pos (lt_of_lt_of_le (by norm_num) A.unit_range.1) (by positivity)

theorem test_tr (g : ℝ) (v : Grid n d → ℝ) :
    (A.test g v)ᵀ = A.test g v := A.net.probe_sym _ _

variable (F : A.net.Transfer) {g β : ℝ}
def moment (g β : ℝ) (v : Grid n d → ℝ) :=
  F.avg g β (double (F.total g) (A.test g v)) / A.rate g

variable [Nonempty κ] (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
  (hc : 1 ≤ β*g^2)
include hg hb

theorem moment_nn (v : Grid n d → ℝ) : 0 ≤ A.moment F g β v :=
  div_nonneg (Time.positive_double (F.total_sym g) hb (A.test_tr _ _)) (A.rate_pos hg).le

include hi hc
theorem scalar_error {v : Grid n d → ℝ} (hv : ∀ x, |v x| ≤ 1) :
    |A.moment F g β v - (∑ e, F.avg g β (A.net.cost (flatten v) e))/A.unit| ≤
      10^(-20:ℤ)*Fintype.card (Grid n d) := by
  have hv' (i : Index n d) : |flatten v i| ≤ 1 := by
    rw [flatten,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hv i.1]
  have hm : (Fintype.card (Index n d):ℝ) = Fintype.card (Grid n d) * (2:ℝ) := by
    simp [Index]
  have hh := F.virial (F.law g β) hg.le hi (F.cold hg.le hb hc) hv'
  have ht := A.net.edge_count
  rw [hm] at ht
  have hu : 0 < A.unit := lt_of_lt_of_le (by norm_num) A.unit_range.1
  have he (x : ℝ) : x/A.unit = g^2*x / A.rate g := by
    unfold rate
    field_simp
  rw [moment,he (∑ e, _),← sub_div,abs_div,abs_of_pos (A.rate_pos hg),div_le_iff₀ (A.rate_pos hg)]
  refine hh.trans ?_
  unfold rate
  have hk : 0 ≤ 10^(-20:ℤ) * g^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right ht hk,
    mul_le_mul_of_nonneg_left A.unit_range.1
      (show 0 ≤ (Fintype.card (Grid n d) : ℝ)*(10^(-20:ℤ)*g^2) by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d))) hk]

variable [NeZero n]
theorem isotropic_error (s : Commute (F.total g) A.net.tally)
    {T : Type} [Fintype T] {w : T → ℝ} {f : T → Grid n d → ℝ} {h k : ℝ}
    (p : Isotropic w f h k) (hf : ∀ t x, |f t x| ≤ 1)
    (hw : ∀ t, 0 ≤ w t) (hc' : ∑ t, w t ≤ 4) :
    |(∑ t, w t * A.moment F g β (f t)) -
      (h*A.cost0 (F.avg g β) + k*A.cost1 (F.avg g β))| ≤
        10^(-18:ℤ)*Fintype.card (Grid n d) := by
  have hu : 0 < A.unit := lt_of_lt_of_le (by norm_num) A.unit_range.1
  have he : ∑ t, w t * ((∑ e, F.avg g β (A.net.cost (flatten (f t)) e))/A.unit) =
      h*A.cost0 (F.avg g β) + k*A.cost1 (F.avg g β) := by
    simp only [← mul_div_assoc,← sum_div,Fabric.Transfer.avg,A.full_filter p (s.smul_left (-β))]
    exact mul_div_cancel_left₀ _ hu.ne'
  rw [← he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hx (t : T) := mul_le_mul_of_nonneg_left (A.scalar_error F hg hi hb hc (hf t)) (hw t)
  simp only [← mul_sub,abs_mul,abs_of_nonneg (hw _)]
  refine (sum_le_sum fun t _ => hx t).trans ?_
  rw [← sum_mul]
  norm_num only
  linarith only [mul_le_mul_of_nonneg_right hc'
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d))),
    Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d))]


end ArrayData

end Dimer
end Mol
end Plaquette
