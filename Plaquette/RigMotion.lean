module

public import Plaquette.RigSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reassemble Wire.forward hopping on every matched pair of microscopic plates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

def joinPort (u v : Point n r) (i j : Copy m) (t : ℝ) (k : Fin 4) :=
  move u.1 v.1 ((u.2,i,k),(v.2,j,k),t)

theorem crossPlate (h : (u,i₀) ≠ (v,j₀)) :
    Lattice.Apart (sitePlate u i₀) (sitePlate v j₀) :=
  seated (installAll n r m) (i:=(u,i₀)) (j:=(v,j₀)) h

theorem physical_shaft (h : (u,i₀) ≠ (v,j₀)) (k : Fin 4) (s : Bool) :
    shaft (sitePlate u i₀) (sitePlate v j₀) (Local.slot k s) true false =
      -hop order (v.1,(v.2,j₀,k),s) (u.1,(u.2,i₀,k),s) := by
  rw [shaft,crossPlate h _ _ true false,physical_plate,physical_plate,install_up,
    install_act,place_eq,place_eq]; rfl

theorem physical_move (h : (u,i₀) ≠ (v,j₀)) (t : ℝ) :
    (∑ k, joinPort u v i₀ j₀ t k) = t • Wire.forward (sitePlate u i₀) (sitePlate v j₀) := by
  rw [Wire.forward,← Equiv.sum_comp enumerate,Fintype.sum_prod_type,smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he (s : Bool) : enumerate (k,s) = Local.slot k s := rfl
  simp only [he,physical_shaft h,joinPort,move,sum_neg_distrib,neg_smul,smul_neg]

theorem physical_both (h : (u,i₀) ≠ (v,j₀)) (t : ℝ) :
    (∑ k, both (joinPort u v i₀ j₀ t k)) = t • Duo.hop2 (sitePlate u i₀) (sitePlate v j₀) := by
  simp only [both,sum_add_distrib,← transpose_sum,physical_move h,transpose_smul,
    oriented (crossPlate h),smul_add]

end Track
end Plaquette
