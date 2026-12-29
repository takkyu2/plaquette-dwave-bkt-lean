module

public import Plaquette.SwellObs
public import Plaquette.LaceAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Testing both electronic winding numbers simultaneously against any function bounded by one. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}


open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

def UnitTest (f : Winding → ℝ) := ∀ m, |f m| ≤ 1
def mean (K : ℝ) (f : Winding → ℝ) :=
  (∑' w, f (twice w) * shape K w) / theta K ^ 2
def test (G : Cell P I E) (k : Option ℕ) (β : ℝ) (n : ℕ) (f : Winding → ℝ) :=
  ∑' w, f w * emptyW G k β n w

def Controls (G : Cell P I E) (k : Option ℕ) (β : ℝ) (n : ℕ) (K t : ℝ) :=
  ∀ f, UnitTest f → |test G k β n f - mean K f| ≤ t

theorem UnitTest.mul (hf : UnitTest f) (w : Winding) (s : ℝ) : |f w*s| ≤ |s| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf w)

theorem UnitTest.sum (hf : UnitTest f) {g : Winding → ℝ} (hg : Summable g) :
    Summable (fun w => f w * g w) :=
  Summable.of_norm_bounded hg.norm fun w => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact hf.mul ..

theorem UnitTest.target (hf : UnitTest f) (hK : 0 < K) (x : Site n) :
    HasSum (fun w => f w * profile K x x w) (mean K f * theta K ^ 2) := by
  have h : Function.support (fun w => f w * profile K x x w) ⊆ Set.range twice :=
    fun w hw => pairPart_supp _ (right_ne_zero_of_mul hw)
  have hs := (hf.sum (profile_sum hK x x)).hasSum
  rw [← twice_inj.tsum_eq h] at hs
  simp_rw [marked,wind_self] at hs
  rw [mean,div_mul_cancel₀ _ (pow_ne_zero 2 (theta_pos hK).ne')]
  exact hs

theorem UnitTest.bdd (hf : UnitTest f) (hK : 0 < K) : |mean K f| ≤ 1 := by
  have hs := hf.target hK (0:Site 0)
  have hp := (profile_sum hK (0:Site 0) 0).hasSum
  rw [← mass, mass_self hK] at hp
  have hl := integrate (fun w => (hf.mul w _).trans_eq
    (abs_of_nonneg (Horizon.positive ..))) hs hp
  rw [abs_mul,abs_of_nonneg (sq_nonneg (theta K))] at hl
  exact (mul_le_mul_iff_of_pos_right (pow_pos (theta_pos hK) 2)).mp (by rw [one_mul];exact hl)

theorem UnitTest.read (hf : UnitTest f) (hk : valid (Mode n P) k) (β : ℝ) :
    HasSum (fun w => f w * closedRatio G k β n w)
      (test G k β n f / emptyW G k β n 0) := by
  exact (((hf.sum (empty_total G k β hk).summable).hasSum).div_const _).congr_fun
    (fun w => (mul_div_assoc _ _ _).symm)

end SpinWave
end Plaquette
