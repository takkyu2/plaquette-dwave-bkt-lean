module

public import Plaquette.SlateWall
public import Plaquette.SlatePeak
public import Plaquette.WaveLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Restriction of the periodic dipole energy to integer coordinates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


open Diagonal SpinWave

def atPoint (n : ℕ) (a b : ℤ) := resistance ((a:Coord n),(b:Coord n)) 0

def constant := shift - log 2 / 2
def offset (n : ℕ) (a b : ℤ) := π * atPoint n a b - ell a b - constant

theorem even_second (n : ℕ) (a b : ℤ) : atPoint n a (-b) = atPoint n a b := by
  simp only [atPoint,resistance_eq,sub_zero,Int.cast_neg,pole_line,mul_neg,C_neg]

theorem transpose (n : ℕ) (a b : ℤ) : atPoint n b a = atPoint n a b := by
  rw [atPoint,atPoint,resistance_eq,resistance_eq,sub_zero,sub_zero,
    ← pole_swap ((a:Coord n),(b:Coord n))]
  rfl

theorem unsigned (n : ℕ) (a b : ℤ) :
    atPoint n |a| |b| = atPoint n a b := by
  have he (a b : ℤ) : atPoint n a |b| = atPoint n a b := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,even_second]
  rw [he,transpose,he,transpose n a b]

theorem lap_point {a : ℤ} (ha : 16 ≤ a) (hm : 2*a ≤ side n) (b : ℤ) :
    lap4 (atPoint n) a b = 2 / (side n:ℝ)^2 := by
  have hn : ((a:Coord n),(b:Coord n)) ≠ (0:Site n) := by
    have hr := rad_int (n:=n) a (by omega)
    intro he
    have hc : (a:Coord n) = 0 := congrArg Prod.fst he
    rw [hc,show rad (0:Coord n) = 0 by simp [rad]] at hr
    omega
  have ht := single_drop ((a:Coord n),(b:Coord n)) 0
  rw [ite_eq_right hn,lap_at,Fintype.sum_bool] at ht
  simp only [step,ite_true,Bool.false_eq_true,ite_false,Prod.mk_add_mk,Prod.mk_sub_mk,
    add_zero,sub_zero,vol] at ht
  simp only [lap4,atPoint,resistance_eq,sub_zero,Int.cast_add,Int.cast_one,Int.cast_sub]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem lap_offset {a : ℤ} (ha : 16 ≤ a) (hm : 2*a ≤ side n) (b : ℤ) :
    |lap4 (offset n) a b| < lap4 (fun i j => wall (side n) i j) a b := by
  have h : lap4 (offset n) a b = 2*π/(side n:ℝ)^2 - delta ell a b := by
    rw [show 2*π/(side n:ℝ)^2 = π*lap4 (atPoint n) a b by rw [lap_point ha hm];ring]
    simp only [lap4,offset,delta,Int.cast_add,Int.cast_sub,Int.cast_one]
    ring
  rw [h]
  have hs := wall_strict (x:=(a:ℝ)) (by exact_mod_cast ha) (b:ℝ) (Lpos n)
  simpa only [lap4,delta,Int.cast_add,Int.cast_sub,Int.cast_one] using hs

end Slate
end Height
end Plaquette
