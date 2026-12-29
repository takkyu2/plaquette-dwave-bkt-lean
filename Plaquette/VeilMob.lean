module

public import Plaquette.VeilZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Forcing a specified set of bonds to be odd in an absolutely summable, possibly signed, current sum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

variable {F : Part n → ℂ} {c : Current n → ℂ}

def Spectrum (F : Part n → ℂ) (c : Current n → ℂ) :=
  ∀ U, HasSum (fun j => char (stains j) U * c j) (F U)

theorem Spectrum.total (h : Spectrum F c) : HasSum c (F ∅) := by
  simpa [char,Odd.parity] using h ∅

theorem Spectrum.mob_has (h : Spectrum F c) (A : Part n) :
    HasSum (fun j => mob (char (stains j)) A * c j) (mob F A) := by
  refine (hasSum_sum (s:=A.powerset) (fun U _ => (h U).mul_left
    ((-1:ℂ)^(A.card-U.card)))).congr_fun fun j => ?_
  simp only [mob,sum_mul,mul_assoc]

def force (F : Part n → ℂ) (A : Part n) := mob F A / (-2:ℂ)^A.card

theorem Spectrum.force_has (h : Spectrum F c) (A : Part n) :
    HasSum (fun j => if A ⊆ stains j then c j else 0) (force F A) := by
  refine ((h.mob_has A).div_const ((-2:ℂ)^A.card)).congr_fun (fun j => ?_)
  rw [select]
  split <;> simp

def cleared (c : Current n → ℂ) (j : Current n) := keep (stains j) * c j

theorem Spectrum.kept (h : Spectrum F c) :
    HasSum (cleared c) (∑ A ∈ (univ:Part n).powerset, mob keep A * force F A) := by
  refine (hasSum_sum (s:=(univ:Part n).powerset)
    (fun A _ => (h.force_has A).mul_left (mob keep A))).congr_fun (fun j => ?_)
  have hh : ((univ:Part n).powerset.filter fun A => A ⊆ stains j) = (stains j).powerset := by
    ext; simp
  simp only [mul_ite,mul_zero,← sum_filter,hh,← sum_mul,mob_total,cleared]

theorem Spectrum.miss (h : Spectrum F c) :
    HasSum (fun j => cleared c j - c j)
      (∑ A ∈ (univ:Part n).powerset.erase ∅, mob keep A * force F A) := by
  have hh := h.kept.sub h.total
  rw [← sum_erase_add _ _ (show ∅ ∈ (univ:Part n).powerset by simp),mob_empty,keep_unit,
    show force F ∅ = F ∅ by simp [force],one_mul,add_sub_cancel_right] at hh
  exact hh

end Veil
end Plaquette
