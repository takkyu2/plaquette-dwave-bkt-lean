module

public import Plaquette.CubeCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-! Products between individual layers and the special cost at the point of injection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable (x : Cube d) {j k : ℕ} (a : Fin 3)

def other (a : Fin 3) := if a = 0 then (1:Fin 3) else 0
def third (a : Fin 3) := if a = 2 then (1:Fin 3) else 2

theorem ray_product (i l u v : ℕ) :
    product (ray x j a i l) (ray x k a u v) =
      product (send (x a) j) (send (x a) k) *
        product (rho (x (other a)) i) (rho (x (other a)) u) *
        product (rho (x (third a)) l) (rho (x (third a)) v) := by
  fin_cases a
  · exact tile_product _ _ _ _ _ _
  · change product (tile (rho (x 0) i) (send (x 1) j) (rho (x 2) l))
      (tile (rho (x 0) u) (send (x 1) k) (rho (x 2) v)) =
        product (send (x 1) j) (send (x 1) k) * product (rho (x 0) i) (rho (x 0) u) *
          product (rho (x 2) l) (rho (x 2) v)
    rw [tile_product,mul_comm (product (rho (x 0) i) _)]
  · change product (tile (rho (x 0) i) (rho (x 1) l) (send (x 2) j))
      (tile (rho (x 0) u) (rho (x 1) v) (send (x 2) k)) =
        product (send (x 2) j) (send (x 2) k) * product (rho (x 0) i) (rho (x 0) u) *
          product (rho (x 1) l) (rho (x 1) v)
    rw [tile_product]; ring

theorem rho_product_pos (y : Cycle d) (i u : ℕ) :
    0 ≤ product (rho y i) (rho y u) :=
  sum_nonneg fun _ _ => mul_nonneg (rho_pos _ _ _) (rho_pos _ _ _)

theorem ray_le (hj : j ≤ k) (hk : k ≤ d) (i l u v : ℕ) :
    product (ray x j a i l) (ray x k a u v) ≤
      share j k * (size d (max i u))⁻¹ * (size d (max l v))⁻¹ := by
  have hp (y : Cycle d) (i u : ℕ) :
      product (rho y i) (rho y u) ≤ (size d (max i u))⁻¹ := by
    rcases le_total i u with he|he
    · rw [max_eq_right he]; exact rho_dot _ _ _
    · rw [max_eq_left he,product_rev]; exact rho_dot _ _ _
  have hs : 0 ≤ share j k := by unfold share; positivity
  rw [ray_product]
  exact mul_le_mul (mul_le_mul (send_cap _ hj hk) (hp _ _ _) (rho_product_pos _ _ _) hs)
    (hp _ _ _) (rho_product_pos _ _ _) (mul_nonneg hs (inv_nonneg.mpr (size_pos _ _).le))

theorem size_mono {j k : ℕ} (h : j ≤ k) : size d j ≤ size d k := by
  unfold size count; gcongr

theorem ray_next (hj : j ≤ k) (hk : k ≤ d) (i l u v : ℕ) :
    product (ray x j a i l) (ray x k a u v) ≤
      share j k * (size d u)⁻¹ * (size d v)⁻¹ := by
  have hs : 0 ≤ share j k := by unfold share; positivity
  exact (ray_le x a hj hk i l u v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (inv_anti₀ (size_pos _ _) (size_mono (le_max_right _ _))) hs)
    (inv_anti₀ (size_pos _ _) (size_mono (le_max_right _ _))) (inv_nonneg.mpr (size_pos _ _).le)
    (mul_nonneg hs (inv_nonneg.mpr (size_pos _ _).le)))

theorem spread_leg (hj : j ≤ k) (hk : k ≤ d) :
    product (spread x j a) (leg x k a) ≤
      share j k * (size d (start a k))⁻¹ * (size d (finish a k))⁻¹ := by
  unfold leg
  by_cases h : j = 0
  · subst j
    change product (blend (ray x 0 a)) _ ≤ _
    rw [blend_prod]
    have hh (i l) := ray_next x a hj hk i l (start a k) (finish a k)
    linarith only [hh 0 0,hh 1 0,hh 0 1,hh 1 1]
  · rw [spread,ite_eq_right h,leg]
    exact ray_next _ _ hj hk _ _ _ _

theorem radial_cap (hd : 1 ≤ d) :
    product (radial x a) (radial x a) ≤ 44/729 := by
  unfold radial
  rw [blend_prod]
  simp only [prod_blend]
  have h (i l u v : ℕ) := ray_le x a (le_refl 0) (Nat.zero_le d) i l u v
  have h0 : size d 0 = 1 := by norm_num [size_of_le (Nat.zero_le _)]
  have h1 : size d 1 = 3 := by norm_num [size_of_le hd]
  have h2 : share 0 0 = 2/9 := by norm_num [share]
  have h10 := h 0 0 0 0
  have h11 := h 0 0 0 1
  have h12 := h 0 0 1 0
  have h13 := h 0 0 1 1
  have h14 := h 0 1 0 0
  have h15 := h 0 1 0 1
  have h16 := h 0 1 1 0
  have h17 := h 0 1 1 1
  have h18 := h 1 0 0 0
  have h19 := h 1 0 0 1
  have h20 := h 1 0 1 0
  have h21 := h 1 0 1 1
  have h22 := h 1 1 0 0
  have h23 := h 1 1 0 1
  have h24 := h 1 1 1 0
  have h25 := h 1 1 1 1
  norm_num [h0,h1,h2] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  linarith only [h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25]

end Flow

end Crystal
end Plaquette
