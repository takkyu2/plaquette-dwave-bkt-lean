module

public import Plaquette.MolAxial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Control of opposite ladder products for the two-orientation molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable (J) [Nonempty J]

theorem Range.pair (h : Range t q w r γ) (d : Bool) :
    rms (measure J t q γ) (key J d * key J (!d) - (r^2) • (1:Double J)) ≤
      3 * delay (pop J) := by
  have he : key J d * key J (!d) - (r^2) • (1:Double J) =
      away J false w - (group J false axial*group J false axial -
        (γ^2) • (1:Double J)) + (1/2:ℝ) • lie (key J d) (key J (!d)) := by
    have hh := key_average J d
    rw [away,← h.circle,lie]
    rw [show modelLength J false = _ from (eq_sub_iff_add_eq.mp hh).symm]
    module
  have hl := legal J t q γ
  rw [he]
  refine (rms_add hl ..).trans ((add_le_add
    ((rms_minus hl ..).trans (add_le_add ((h.tight J).both _) (h.vertical J false)))
    (le_refl _)).trans ?_)
  rw [rms_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have ht := (rms_bound hl _).trans ((key_simple J d).comm (key_simple J (!d)))
  unfold delay
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,inv_pos.mpr (pop_pos J)]

theorem Range.cancel (h : Range t q w r γ) (c d : Bool) :
    rms (measure J t q γ) (key J (!d) * group J c (Crown.ladder d) - (r^2) • (1:Double J)) ≤
      4 * delay (pop J) := by
  have hl := legal J t q γ
  have ht := h.pair J (!d)
  rw [Bool.not_not] at ht
  have hv := (rms_left hl ..).trans (mul_le_mul (key_simple J (!d)).norm
    (h.ladder J c d) (rms_nn ..) zero_le_one)
  have he := (rms_add hl ..).trans (add_le_add hv ht)
  rw [mul_sub,sub_add_sub_cancel] at he
  refine he.trans ?_
  unfold delay
  linarith [one_div_pos.mpr (pop_pos J)]

end Twins
end Crown
end Plaquette
