module

public import Plaquette.Rotate3
public import Plaquette.Dynamic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Two opposite rotations. For the lower bound the comparison is
with the positive high-sector energy, leaving all expectations in the unrotated state. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {α : Type} [Fintype α]

theorem lie_neg (A B : Sq α) : lie (-A) B = - lie A B := by
  rw [lie,lie,neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem neg_lie (A B : Sq α) : lie A (-B) = - lie A B := by
  rw [lie,lie,neg_mul,mul_neg,neg_sub_neg,neg_sub]


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


omit [Fintype I] in
theorem hop_accel : ‖lie G.rotation (lie G.rotation G.hopping)‖ ≤
    (Fintype.card E : ℝ)*2000000000000 :=
  G.bulk_norm G.on_T (fun e => (G.T_norm e).trans (by norm_num))

omit [Fintype I] in
theorem paid_accel : ‖lie G.rotation (lie G.rotation G.paid)‖ ≤
    (Fintype.card E : ℝ)*2000000000000 :=
  G.bulk_norm G.on_O (fun e => (G.O_norm e).trans (by norm_num))

omit [Fintype I] in
theorem rem_accel : ‖lie G.rotation (lie G.rotation G.remainder)‖ ≤
    (Fintype.card E : ℝ)*2000000000000 :=
  G.bulk_norm G.on_R G.R_norm

theorem forward {g : ℝ} (hg : 0 ≤ g) :
    ‖rot G.rotation g (G.ham g) - (G.reserve g + g^2 • G.second)‖ ≤
      Fintype.card E * 4000000000000 * g^3 := by
  have ht := rot_energy G.rotation_skew G.initial G.hopping hg
  rw [G.cancel,neg_lie,neg_lie,norm_neg,smul_neg,← sub_eq_add_neg,← sub_eq_add_neg,
    ← G.rem_eq,← G.second_eq] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by
    linarith only [G.paid_accel,G.hop_accel]) (by positivity))

theorem backward {g : ℝ} (hg : 0 ≤ g) :
    ‖rot (-G.rotation) g (G.reserve g) - (G.ham g - g^2 • G.second)‖ ≤
      Fintype.card E * 4000000000000 * g^3 := by
  have hs : (-G.rotation)ᵀ = -(-G.rotation) := by rw [transpose_neg,G.rotation_skew]
  have ht := rot_energy hs G.initial G.remainder hg
  have he : G.remainder + (1/2:ℝ) • G.paid = G.hopping - (1/2:ℝ) • G.paid := by
    rw [G.rem_eq]
    module
  have hu : G.remainder + G.paid = G.hopping := by rw [G.rem_eq,sub_add_cancel]
  simp only [lie_neg,G.cancel,neg_neg,neg_lie,hu,he,← G.second_eq,smul_neg,
    ← sub_eq_add_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by
    linarith only [G.paid_accel,G.rem_accel]) (by positivity))

end Net
end Lattice
end Plaquette
