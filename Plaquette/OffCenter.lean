module

public import Plaquette.ThermalBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sharp one-half constant for mixed heat moments after subtracting the midpoint. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time

open Surface
namespace Band
variable {N : ℕ} {β x y z d : ℝ}


theorem load_price (h : Fits β N) (hxy : x ≤ y) (u : Fin (N+1)) :
    Real.exp (-β*x) * fade (y-x) 160 * (1-fade (y-x) (80*N)) ≤
      (y-x) * loadK β x y u := by
  let p := Real.exp (-β*x)
  have hp := Real.exp_pos (-β*x)
  have hd := sub_nonneg.mpr hxy
  have hh (j : Fin N) : p*lossStep (y-x) j + p*lossStep (y-x) j.rev ≤
      (160*(y-x))*K β x y (shell j) := by
    have h₁ := fade_anti hd (show shell j ≤ shell j + 80 by linarith)
    have h₂ := fade_anti hd (show β - shell j ≤ shell j.rev + 80 by
      rw [flip_shell]; linarith only [h.right])
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 80*(y-x) by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 80*(y-x) by positivity)
    rw [← mul_add,K_split]
    unfold p
    linarith only [mul_le_mul_of_nonneg_left (add_le_add ((loss_charge _ _).trans h₃)
      ((loss_charge _ _).trans h₄)) hp.le]
  have hv := cyclic_price (K β x y) (fun j => p * lossStep (y-x) j) _ hh u
  rw [← Finset.mul_sum,loss_exact] at hv
  unfold loadK
  unfold p at hv
  linarith only [hv]

theorem rising (h : Fits β N) (hxy : x ≤ y) (u : Fin (N+1)) :
    4 * changeK β x y ^ 2 ≤ energyK β x y * loadK β x y u := by
  have hp := (Real.exp_pos (-β*x)).le
  have hd := sub_nonneg.mpr hxy
  have hs := sub_nonneg.mpr (show K β x y (β/2) ≤ K β x y 4176 from K_min _ _ _ _)
  have hn := sub_nonneg.mpr (fade_one hd (80*N) (by positivity))
  have ht := sub_le_sub_left
    (fade_anti hd (show 80*N ≤ β by linarith only [h.left])) 1
  have he := mul_le_mul (mul_le_mul_of_nonneg_left ht hp)
    (load_price h hxy u)
    (mul_nonneg (mul_nonneg hp (fade_pos _ _).le) hn) (mul_nonneg hp (hn.trans ht))
  have hv := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)
    (change_top h hxy) 2
  rw [show (160:ℝ) = 80+80 by norm_num,fade_add] at he
  rw [energy_eq,changeK]
  linarith only [he,hv]

theorem thermal_band (h : Fits β N) (x y : ℝ) (u : Fin (N+1)) :
    4 * changeK β x y ^ 2 ≤ energyK β x y * loadK β x y u := by
  rcases le_total x y with he|he
  · exact rising h he u
  · have hh := rising h he u
    unfold changeK loadK energyK at hh ⊢
    rw [K_swap β y] at hh
    linarith only [hh]

theorem center_band (β x y : ℝ) (u : Fin (N+1)) :
    80*N * K β x y (β/2) ≤ loadK β x y u := by
  have hv := cyclic_price (K β x y) (fun _ : Fin N => K β x y (β/2)) 2
    (fun j => by linarith only [K_min β x y (shell j)]) u
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hv
  unfold loadK
  linarith only [hv]

theorem bilinear_band (h : Fits β N) (x y : ℝ) (u : Fin (N+1)) (r s : ℝ) :
    4 * changeK β x y * r * s ≤ energyK β x y * s^2 + loadK β x y u * r^2 := by
  have he : 0 ≤ energyK β x y := by
    have hp : 0 ≤ β := by linarith only [h.wide]
    unfold energyK
    rcases le_total x y with e|e
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left e (by linarith)))) (sub_nonneg.mpr e)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left e (by linarith)))) (sub_nonpos.mpr e)
  have hp := (mul_pos (show (0:ℝ)<80 by norm_num)
    (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by have := h.many; omega))).le
  have hu := (mul_nonneg hp (K_pos β x y (β/2)).le).trans (center_band β x y u)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (thermal_band h x y u)
    (show 0 ≤ r^2*s^2 by positivity),
    sq_nonneg (energyK β x y*s^2-loadK β x y u*r^2)]

end Band


end Time

end Lattice
end Plaquette
