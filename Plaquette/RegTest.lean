module

public import Plaquette.ChargeVar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Closure of continuation tests under addition, multiplication, translation of charge, and Gaussian convolution. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ}

variable {P Q : Tagged n → ℂ}

theorem Regular.add (h : Regular P) (g : Regular Q) :
    Regular (fun z => P z + Q z) := fun m u => (h m u).add (g m u)
theorem Regular.sub (h : Regular P) (g : Regular Q) :
    Regular (fun z => P z - Q z) := fun m u => (h m u).sub (g m u)
theorem Regular.mul (h : Regular P) (g : Regular Q) :
    Regular (fun z => P z * Q z) := fun m u => (h m u).mul (g m u)
theorem Regular.scale (h : Regular P) (c : ℂ) :
    Regular (fun z => c * P z) :=
  fun m u => (analyticAt_const (v:=c)).mul (h m u)

theorem Regular.sum {I : Type} (s : Finset I) {f : I → Tagged n → ℂ}
    (h : ∀ i ∈ s, Regular (f i)) : Regular (fun z => ∑ i ∈ s, f i z) :=
  fun m u => s.analyticAt_fun_sum (fun i hi => h i hi m u)

theorem Regular.shift (h : Regular P) (w : Tagged n) : Regular (fun z => P (z+w)) := by
  intro m u
  exact (h (m+w.1) _).comp (analyticAt_id.add (analyticAt_const (v:=w.2)))

theorem Regular.opposite (h : Regular P) : Regular (fun z => P (-z)) :=
  fun m _u => (h (-m) _).comp analyticAt_id.neg

theorem read_at (x : Site n) (u : Z n) : AnalyticAt ℂ (fun z : Z n => z x) u :=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Site n => ℂ) x).analyticAt _

def pairWith (f : Face n) (z : Z n) := ∑ x, z x * (f x:ℂ)
theorem pair_regular (f : Face n) : Entire (pairWith f) :=
  fun u => univ.analyticAt_fun_sum (fun x _ => (read_at x u).mul (analyticAt_const (v:=(f x:ℂ))))

theorem pair_value (f x y : Face n) :
    pairWith f (pack x y) = (↑(x ⬝ᵥ f):ℂ) + ↑(y ⬝ᵥ f)*Complex.I := by
  unfold pairWith pack dotProduct
  push_cast
  rw [Finset.sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def quadratic (C : Height.Op n) (z : Z n) := ∑ i, z i * pairWith (C i) z
def cook (C : Height.Op n) (z : Tagged n) := Complex.exp (quadratic C z.2/2)

theorem quadratic_regular (C : Height.Op n) : Entire (quadratic C) := by
  intro u
  exact univ.analyticAt_fun_sum (fun x _ => (read_at x u).mul (pair_regular (C x) u))

theorem cook_regular (C : Height.Op n) : Regular (cook C) :=
  fun _ u => ((quadratic_regular C u).div_const (c:=2)).cexp

theorem quadratic_value {C : Height.Op n} (hc : C.IsSymm) (x y : Face n) :
    quadratic C (pack x y) / 2 = quadC C x y := by
  have hx (i : Site n) : pairWith (C i) (pack x y) =
      ((C *ᵥ x) i:ℂ) + ((C *ᵥ y) i:ℂ)*Complex.I := by
    rw [pair_value,dotProduct_comm x,dotProduct_comm y]
    rfl
  have hh : quadratic C (pack x y) =
      (bil C x x:ℂ) - bil C y y + ((bil C x y:ℂ)+bil C y x)*Complex.I := by
    simp only [quadratic,hx,bil,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
      ← sum_sub_distrib,← sum_add_distrib,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold pack
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hh,bil_symm hc x y,quadC]
  push_cast
  ring

theorem cook_eq {C : Height.Op n} (hc : C.IsSymm) (m : ℤ) (x y : Face n) :
    cook C (tag m x y) = heat C x y := by
  unfold cook tag heat
  simp only [quadratic_value hc]

end Test
end Plaquette
