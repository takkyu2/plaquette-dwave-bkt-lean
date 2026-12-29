module

public import Plaquette.PoleDist
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Fourier modes on the same square tori as the electronic system. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}

abbrev e (x : Coord n) := ZMod.stdAddChar x
def C (x : Coord n) := (e x).re
def S (x : Coord n) := (e x).im

theorem e_add (a b : Coord n) : e (a+b) = e a*e b := AddChar.map_add_eq_mul _ _ _
@[simp] theorem e_zero : e (0 : Coord n) = 1 := AddChar.map_zero_eq_one _
theorem e_inj : Function.Injective (e (n:=n)) := ZMod.injective_stdAddChar
theorem e_unit (x : Coord n) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_neg (x : Coord n) : e (-x) = conj (e x) := by
  apply mul_left_cancel₀ (show e x ≠ 0 from norm_ne_zero_iff.mp (by rw [e_unit]; norm_num))
  rw [← e_add,add_neg_cancel,e_zero,Complex.mul_conj,← Complex.sq_norm,e_unit]
  simp

theorem circle (x : Coord n) : C x^2 + S x^2 = 1 := by
  have h := Complex.sq_norm_sub_sq_re (e x)
  rw [e_unit] at h
  unfold C S
  linarith only [h]

theorem abs_C (x : Coord n) : |C x| ≤ 1 :=
  (Complex.abs_re_le_norm (e x)).trans_eq (e_unit x)
theorem abs_S (x : Coord n) : |S x| ≤ 1 :=
  (Complex.abs_im_le_norm (e x)).trans_eq (e_unit x)

@[simp] theorem C_zero : C (0 : Coord n) = 1 := by simp [C]
@[simp] theorem S_zero : S (0 : Coord n) = 0 := by simp [S]

theorem C_eq_one {x : Coord n} : C x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have hs := circle x
    rw [h] at hs
    have he : S x = 0 := by nlinarith only [hs]
    apply e_inj
    rw [e_zero]
    exact Complex.ext h he
  rintro rfl;exact C_zero

@[simp] theorem C_neg (x : Coord n) : C (-x) = C x := by rw [C,e_neg,Complex.conj_re]; rfl
@[simp] theorem S_neg (x : Coord n) : S (-x) = -S x := by rw [S,e_neg,Complex.conj_im]; rfl

theorem C_add (x y : Coord n) : C (x+y) = C x*C y - S x*S y := by
  rw [C,e_add,Complex.mul_re];rfl
theorem S_add (x y : Coord n) : S (x+y) = C x*S y + S x*C y := by
  rw [S,e_add,Complex.mul_im];rfl
theorem C_sub (x y : Coord n) : C (x-y) = C x*C y + S x*S y := by
  simp [sub_eq_add_neg,C_add]
theorem S_sub (x y : Coord n) : S (x-y) = S x*C y - C x*S y := by
  rw [sub_eq_add_neg,S_add,C_neg,S_neg];ring

theorem e_sum (x : Coord n) :
    ∑ y, e (y*x) = if x = 0 then (Fintype.card (Coord n):ℂ) else 0 := by
  simpa only [Nat.cast_ite,Nat.cast_zero] using
    AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar _)

@[simp] theorem size (n : ℕ) : Fintype.card (Coord n) = side n := ZMod.card _
theorem Lpos (n : ℕ) : 0 < (side n:ℝ) := by unfold side; positivity

def phase (p x : Site n) := p.1*x.1 + p.2*x.2
def wave (p x : Site n) := C (phase p x)
def lam (p : Site n) := 2*(2-C p.1-C p.2)

theorem wave_swap (p x : Site n) : wave p x = wave x p := by
  simp only [wave,phase,mul_comm]

@[simp] theorem wave_zero (x : Site n) : wave 0 x = 1 := by simp [wave,phase]

theorem wave_sum (p : Site n) : ∑ x, wave p x = if p = 0 then vol n else 0 := by
  have h : ∑ x, e (phase x p) = if p = 0 then (side n:ℂ)^2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [phase,e_add,← Finset.mul_sum,← Finset.sum_mul,e_sum,size]
    by_cases h₁ : p.1 = 0 <;> by_cases h₂ : p.2 = 0 <;>
      simp [h₁,h₂,Prod.ext_iff,sq]
  rw [show (fun x => wave p x) = fun x => wave x p from funext (wave_swap p)]
  unfold wave C
  rw [← Complex.re_sum,h]
  split <;> simp [vol,sq]

theorem lam_zero (p : Site n) : lam p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold lam at h
    have h₁ := le_trans (le_abs_self _) (abs_C p.1)
    have h₂ := le_trans (le_abs_self _) (abs_C p.2)
    exact Prod.ext (C_eq_one.mp (by linarith)) (C_eq_one.mp (by linarith))
  rintro rfl
  simp [lam]
  norm_num

theorem lap_wave (p x : Site n) : (lap n *ᵥ wave p) x = lam p * wave p x := by
  have h (a : Bool) : phase p (x + step a) = phase p x + coord a p ∧
      phase p (x - step a) = phase p x - coord a p := by
    cases a <;> constructor <;> simp [phase,coord,step,mul_add,mul_sub] <;> abel
  rw [lap_at,Fintype.sum_bool]
  simp only [wave,(h _).1,(h _).2,C_add,C_sub,lam]
  simp [coord]
  ring

end Diagonal
end Height
end Plaquette
