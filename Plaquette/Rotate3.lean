module

public import Plaquette.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A controlled cubic remainder. The double commutator is applied to
the bond terms only, regardless of the size of the unperturbed energy. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {S : Sq κ} (hs : Sᵀ = -S)
include hs

theorem rot_cubic (B : Sq κ) {g : ℝ} (hg : 0 ≤ g) :
    ‖rot S g B - B - g • lie S B - (g^2/2) • lie S (lie S B)‖ ≤
      ‖lie S (lie S (lie S B))‖ * g^3 := by
  have hd (t : ℝ) : HasDerivAt
      (fun s => rot S s B - B - s • lie S B - (s^2/2) • lie S (lie S B))
      (rot S t (lie S B) - lie S B - t • lie S (lie S B)) t := by
    have he : HasDerivAt (fun x : ℝ => x^2 / 2) t t := by
      have hh := ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2
      simp only [one_mul,mul_one,add_self_div_two] at hh
      simpa only [sq] using hh
    simpa only [one_smul] using (((rot_deriv S B t).sub_const B).fun_sub
      ((hasDerivAt_id' t).smul_const (lie S B))).fun_sub (he.smul_const (lie S (lie S B)))
  have ht := segment_bound hg hd (fun t h₁ h₂ => (rot_accel hs (lie S B) h₁).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (norm_nonneg _)))
  rw [rot_zero,sub_self,zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,zero_smul,sub_zero,sub_zero,mul_assoc,← pow_succ] at ht
  exact ht

theorem rot_energy (B D : Sq κ) {g : ℝ} (hg : 0 ≤ g) :
    ‖rot S g (B + g • D) - (B + g • (D + lie S B) +
      g^2 • lie S (D + (1/2:ℝ) • lie S B))‖ ≤
      (‖lie S (lie S (lie S B))‖ + ‖lie S (lie S D)‖) * g^3 := by
  have he := rot_cubic hs B hg
  have hf := rot_accel hs D hg
  have hw : ‖g • (rot S g D - D - g • lie S D)‖ ≤ ‖lie S (lie S D)‖ * g^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left hf hg).trans_eq (by ring)
  have ht := plus_cap he hw
  rw [rot_add,rot_scale,lie_add S D,lie_smul,add_mul]
  refine le_trans (le_of_eq ?_) ht
  congr 1
  module

end Lattice
end Plaquette
