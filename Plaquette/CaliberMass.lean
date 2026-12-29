module

public import Plaquette.Spectrum
public import Plaquette.MixSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Total absolute weight of the signed pair coefficients on one plane. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {N n M : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (σ : U → Fin M → Local.Orb → W)


omit [DecidableEq U] in
theorem weight_mass {x : U → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ∑ i, x i = 1)
    (hM : 0 < M) (hN : 0 < N) :
    ∑ i, |normalized M N x i| ≤ 1.36 := by
  have he (i : Index U M N) : |normalized M N x i| = (gain M N)⁻¹*x i.1 := by
    rw [normalized,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (gain_pos hM hN)),
      weigh,abs_mul,abs_of_nonneg (hx i.1)]
    cases h : i.2.2.2.1 <;> simp [Local.polarity]
  simp only [he,Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_ofNat,← Finset.mul_sum,hm]
  have ht := strength_pos
  rw [mul_one]
  unfold gain
  field_simp
  linarith only [strength_floor]

end Phase

end Surface
end Plaquette
