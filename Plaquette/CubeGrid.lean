module

public import Plaquette.LineEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Functions and bond currents on a cubic torus, with the ordinary unnormalized scalar product. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


abbrev Cube (d : ℕ) := Grid 3 d
abbrev Profile (d : ℕ) := Cube d → ℝ
abbrev Wire (d : ℕ) := Fin 3 → Profile d

def triple (d : ℕ) : Cycle d × Cycle d × Cycle d ≃ Cube d where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun y := (y 0,y 1,y 2)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

theorem cube_sum (f : Profile d) :
    ∑ x, f x = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  rw [← Equiv.sum_comp (triple d)]
  simp only [Fintype.sum_prod_type]
  rfl

def tile (A B C : Cycle d → ℝ) (x : Cube d) := A (x 0)*B (x 1)*C (x 2)

def massAt (x : Cube d) (k : ℕ) :=
  tile (rho (x 0) k) (rho (x 1) k) (rho (x 2) k)

def product {X : Type} [Fintype X] (u v : X → ℝ) := ∑ i, u i * v i

def work (U V : Wire d) := ∑ a, product (U a) (V a)
def gradient (f : Profile d) : Wire d := fun a x => f x - f (step a x)

theorem work_dir (f h : Profile d) : work (gradient f) (gradient h) = dir f h := rfl

theorem work_symm (U V : Wire d) : work U V = work V U :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem work_pos (U : Wire d) : 0 ≤ work U U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem product_rev {X : Type} [Fintype X] (u v : X → ℝ) :
    product u v = product v u := sum_congr rfl fun _ _ => mul_comm _ _

theorem tile_product (A B C U V W : Cycle d → ℝ) :
    product (tile A B C) (tile U V W) = product A U * product B V * product C W := by
  rw [product,cube_sum]
  conv_rhs => unfold product
  conv_rhs =>
    rw [mul_assoc,Finset.sum_mul]
    arg 2; ext x; rw [Finset.sum_mul,Finset.mul_sum]
    arg 2; ext y; rw [← mul_assoc,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  change A x * B y * C z * (U x * V y * W z) = _
  ring

variable (x : Cube d) (f : Profile d)

theorem mass_start : product (massAt x 0) f = f x := by
  have hs : ![x 0,x 1,x 2] = x := by funext i; fin_cases i <;> rfl
  rw [product,cube_sum]
  change (∑ i, ∑ j, ∑ k, rho (x 0) 0 i * rho (x 1) 0 j * rho (x 2) 0 k * f ![i,j,k]) = _
  simp [rho_zero,atomAt,ite_mul,hs]

def total (d : ℕ) := (Fintype.card (Cube d) : ℝ)
theorem total_eq (d : ℕ) : total d = (2*((d:ℝ)+1))^3 := by
  rw [total,Fintype.card_congr (triple d).symm]
  simp [Cycle,pow_succ,mul_assoc]

theorem total_pos (d : ℕ) : 0 < total d := by rw [total_eq]; positivity

def expectation (f : Profile d) := (∑ z, f z) / total d

theorem mass_end : product (massAt x (d+1)) f = expectation f := by
  rw [product,expectation,Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [massAt,tile,rho_end,total_eq,size_last,div_eq_mul_inv,← inv_pow]
  ring

theorem shiftX (i j k : Cycle d) : step 0 ![i,j,k] = ![i+1,j,k] := by
  funext a; fin_cases a <;> rfl
theorem shiftY (i j k : Cycle d) : step 1 ![i,j,k] = ![i,j+1,k] := by
  funext a; fin_cases a <;> rfl
theorem shiftZ (i j k : Cycle d) : step 2 ![i,j,k] = ![i,j,k+1] := by
  funext a; fin_cases a <;> rfl

end Flow

end Crystal
end Plaquette
