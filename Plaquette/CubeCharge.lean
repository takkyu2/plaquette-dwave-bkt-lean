module

public import Plaquette.CubeAxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! First step averaged over the six axis orderings. Subsequent steps move one coordinate at a time. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable (x : Cube d)

def ray (k : ℕ) (a : Fin 3) (i j : ℕ) : Profile d :=
  ![tile (send (x 0) k) (rho (x 1) i) (rho (x 2) j),
    tile (rho (x 0) i) (send (x 1) k) (rho (x 2) j),
    tile (rho (x 0) i) (rho (x 1) j) (send (x 2) k)] a

def start (a : Fin 3) (k : ℕ) := if a = 0 then k else k+1
def finish (a : Fin 3) (k : ℕ) := if a = 2 then k+1 else k

def leg (k : ℕ) : Wire d := fun a => ray x k a (start a k) (finish a k)

def blend {V : Type} [AddCommGroup V] [Module ℝ V] (U : ℕ → ℕ → V) :=
  (1/6:ℝ) • ((2:ℝ) • U 0 0 + U 1 0 + U 0 1 + (2:ℝ) • U 1 1)

def radial : Wire d := fun a => blend (ray x 0 a)

theorem blend_prod (U : ℕ → ℕ → Profile d) (v : Profile d) :
    product (blend U) v =
      (2*product (U 0 0) v + product (U 1 0) v + product (U 0 1) v +
        2*product (U 1 1) v)/6 := by
  simp only [blend,product,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem prod_blend (v : Profile d) (U : ℕ → ℕ → Profile d) :
    product v (blend U) =
      (2*product v (U 0 0) + product v (U 1 0) + product v (U 0 1) +
        2*product v (U 1 1))/6 := by
  rw [product_rev,blend_prod]
  simp only [product_rev v]

def corner (f : Profile d) (i j k : ℕ) :=
  product (tile (rho (x 0) i) (rho (x 1) j) (rho (x 2) k)) f

variable {k : ℕ} (hk : k ≤ d) (f : Profile d)

include hk in
theorem leg_charge :
    work (leg x k) (gradient f) = product (massAt x k) f - product (massAt x (k+1)) f := by
  rw [work,Fin.sum_univ_three]
  change product (tile (send _ k) _ _) (gradient f 0) +
    product (tile _ (send _ k) _) (gradient f 1) +
    product (tile _ _ (send _ k)) (gradient f 2) = _
  rw [throughX x hk,throughY x hk,throughZ x hk]
  norm_num [massAt,start,finish]

theorem radial_charge :
    work (radial x) (gradient f) = product (massAt x 0) f - product (massAt x 1) f := by
  have hX (i j : ℕ) : product (ray x 0 0 i j) (gradient f 0) =
      corner x f 0 i j - corner x f 1 i j := throughX x (Nat.zero_le _) f _ _
  have hY (i j : ℕ) : product (ray x 0 1 i j) (gradient f 1) =
      corner x f i 0 j - corner x f i 1 j := throughY x (Nat.zero_le _) f _ _
  have hZ (i j : ℕ) : product (ray x 0 2 i j) (gradient f 2) =
      corner x f i j 0 - corner x f i j 1 := throughZ x (Nat.zero_le _) f _ _
  rw [work,Fin.sum_univ_three]
  change _ = corner x f 0 0 0 - corner x f 1 1 1
  simp only [radial,blend_prod,hX,hY,hZ]
  ring

def spread (k : ℕ) := if k = 0 then radial x else leg x k

include hk in
theorem spread_charge :
    work (spread x k) (gradient f) = product (massAt x k) f - product (massAt x (k+1)) f := by
  by_cases h : k = 0
  · subst k; exact radial_charge x f
  · rw [spread,ite_eq_right h,leg_charge x hk]

end Flow

end Crystal
end Plaquette
