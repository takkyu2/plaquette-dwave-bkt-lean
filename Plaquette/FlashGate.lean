module

public import Plaquette.FlashSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Exact coupling of the sparse signal to each selected molecule, with a finite cost at every fixed width. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

def amplitude (g δ : ℝ) := Real.sqrt (δ * (g * ((1-S.ξ)/2)))
def radius (g δ : ℝ) := (2 * amplitude S g δ)⁻¹
def price (g δ : ℝ) := (∑ m, chargeWeight S σ m ^ 2 * (radius S g δ ^ 2)^2) / 2

theorem price_nonneg (g δ : ℝ) : 0 ≤ price S σ g δ :=
  div_nonneg (sum_nonneg fun _ _ => by positivity) (by norm_num)

theorem charges [Fintype I] (g δ : ℝ) (w : I → ℝ) :
    ∑ i, coeff S σ w i ^ 2 * (radius S g δ ^ 2)^2 =
      2 * price S σ g δ * ∑ i, w i^2 := by
  rw [price,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun m _ => by rw [coeff]; ring

theorem amplitude_pos (hg : 0 < g) (hδ : 0 < δ) : 0 < amplitude S g δ := by
  have hi : 0 < 1-S.ξ := sub_pos.mpr (S.complement.2.trans_lt (by norm_num))
  unfold amplitude; positivity

theorem factor (hg : 0 < g) (hδ : 0 < δ) (j : Channel) (h : Bool) :
    Real.sqrt (δ*(g*channelRate S (.inl j) h)) = amplitude S g δ * root S h := by
  rw [channelRate,weight,← mul_assoc g,← mul_assoc δ,Real.sqrt_mul]
  · rfl
  exact (Real.sqrt_pos.mp (amplitude_pos S hg hδ)).le

variable (a : Fin n) (b : Cycle d)
def wall (g β δ : ℝ) := board S g a b (Blink.span β δ)

theorem coupled (hg : 0 < g) (hδ : 0 < δ) (β : ℝ) (i : Slot (Face a d)) :
    Coupled (wall S a b g β δ) (emit S σ a (radius S g δ) i)
      (sourceAt S σ (desk a) (liftCell (Surface.rim d) i)) := by
  intro u z
  cases z
  · simp [emit,sourceAt,active]
  rw [emit_insert,sourceAt,active,ite_eq_left rfl,decompose]
  refine sum_congr rfl fun h _ => ?_
  have hp : (wall S a b g β δ).pass true (gate a i u h) =
      Real.sqrt (δ*(g*channelRate S (.inl (duet i.2.2.1 u)) h)) •
        merge (desk a (Surface.rim d i.1)) h (.inl (duet i.2.2.1 u)) i.2.1 := rfl
  rw [hp,factor S hg hδ,smul_smul,smul_smul,radius]
  congr 1
  have ha := amplitude_pos S hg hδ
  unfold liftCell
  dsimp
  field_simp

end Flash
end Fold


end Dimer
end Mol
end Plaquette
