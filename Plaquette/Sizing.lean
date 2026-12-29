module

public import Plaquette.TurnFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Cost of a single square expansion in each of the two spatial norms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def linePrice (d k : ℕ) :=
  pref d k ^ 2 * (2*((k:ℝ)+1)*((2*k+1)*(2*k+3))/3)

def expenditure (d k : ℕ) :=
  linePrice d k * ((size d k)⁻¹ + 3*(size d (k+1))⁻¹) / 2

def breadth (d k : ℕ) :=
  (size d k)⁻¹ ^ 2 + 3*(size d (k+1))⁻¹ ^ 2

theorem expend_pos (d k : ℕ) : 0 < expenditure d k := by
  have h := size_pos d k
  have h' := size_pos d (k+1)
  have hp := pref_pos d k
  unfold expenditure linePrice; positivity

theorem mean_dot (x : Cycle d) (k : ℕ) :
    ∑ i, meanLine x k i * meanLine x k i ≤
      ((size d k)⁻¹ + 3*(size d (k+1))⁻¹)/4 := by
  have he (i : Cycle d) : meanLine x k i * meanLine x k i =
      (rho x k i*rho x k i + 2*(rho x k i*rho x (k+1) i) +
        rho x (k+1) i*rho x (k+1) i)/4 := by
    unfold meanLine; ring
  simp only [he,← Finset.sum_div,sum_add_distrib,← Finset.mul_sum]
  linarith only [rho_dot x k k,rho_dot x k (k+1),rho_dot x (k+1) (k+1)]

theorem send_self (x : Cycle d) (hk : k ≤ d) :
    ∑ i, send x k i * send x k i = linePrice d k := by
  rw [send_dot x le_rfl hk,linePrice,sq]

theorem fan_power (x : Board d) (hk : k ≤ d) :
    action (fans x k) (fans x k) ≤ expenditure d k := by
  rw [action,Fin.sum_univ_two]
  simp only [fans,Matrix.cons_val_zero,Matrix.cons_val_one,field_inner,send_self _ hk]
  have hp : 0 ≤ linePrice d k := by unfold linePrice; positivity
  linarith only [mul_le_mul_of_nonneg_left (mean_dot (x 1) k) hp,
    mul_le_mul_of_nonneg_left (mean_dot (x 0) k) hp,show expenditure d k =
      linePrice d k * ((size d k)⁻¹ + 3*(size d (k+1))⁻¹) / 2 from rfl]

theorem pad_dot (x : Board d) (j k : ℕ) :
    (∑ z, pad x j z * pad x k z) ≤ (size d k)⁻¹ ^ 2 := by
  have he := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (pad_cap x k z) (pad_pos x j z)
  rwa [← Finset.sum_mul,pad_mass,one_mul] at he

theorem breadth_cap (x : Board d) (k : ℕ) :
    ∑ z, (pad x k z + pad x (k+1) z)^2 ≤ breadth d k := by
  have he (z : Board d) : (pad x k z + pad x (k+1) z)^2 =
      pad x k z*pad x k z + 2*(pad x k z*pad x (k+1) z) +
      pad x (k+1) z*pad x (k+1) z := by ring
  simp only [he,sum_add_distrib,← Finset.mul_sum,breadth]
  linarith only [pad_dot x k k,pad_dot x k (k+1),pad_dot x (k+1) (k+1)]

end Sheet

end Crystal
end Plaquette
