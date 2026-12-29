module

public import Plaquette.PoolActs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite collection of additional, possibly signed real-current activities. The Gaussian counterterm is entirely separate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

structure Circuit (n : ℕ) (α : Type) where
  gate : Contact α
  list : Finset α
  site : α → Label n
  wire : α → Flow n

namespace Circuit
variable (C : Circuit n α)
variable {f g : α → ℝ}

def pool (f : α → ℝ) : Pool n α where
  gate := C.gate
  list := C.list
  label := C.site
  value i := (C.wire i,0)
  degree _ := 2
  wt _ i := f i

def ramp (a : ℝ) := 3 * Choices.weight a
def tax (a : ℝ) (f : α → ℝ) (i : α) :=
  boost a ^ 2 * ramp a ^ (C.site i).card * (|f i| * Real.exp (Theta.rate (Theta.low a) * weight (C.wire i)))

structure Localized : Prop where
  labels : ∀ i ∈ C.list, C.site i ∈ Coarse.labels n 0
  wire : ∀ i ∈ C.list, Reaches (C.site i) (margin 0) (C.wire i)
  close : ∀ i ∈ C.list, ∀ l ∈ C.list, C.gate.hit i l → (graph (reach 0) C.site).hit i l

def Budget (a : ℝ) (f : α → ℝ) := LocalSum 0 C.list C.site (C.tax a f) Pool.spare

theorem plain (f : α → ℝ) : (C.pool f).Plain := fun _ _ => rfl

theorem higher (f : α → ℝ) : (C.pool f).Higher := fun _ _ => le_rfl

theorem smooth (f : α → ℝ) (S : Set ℝ) : (C.pool f).Smooth S :=
  fun _ _ => continuousOn_const

theorem rated_le (ha : Big a) (hx : z ∈ Theta.interval a) (f : α → ℝ) (i : α) :
    (C.pool f).rated a (Theta.root a z) z i ≤ C.tax a f i := by
  have hh : 1 ≤ Choices.weight a := by linarith [ha.weight_large]
  have hv : 1 ≤ ramp a := by unfold ramp;linarith
  have ht := (full_exp hh (C.site i)).trans
    (pow_le_pow_right₀ hv (tiles_card 0 (C.site i)))
  have hp : 0 ≤ ramp a := by linarith
  have hb := Theta.Width.bill ha hx
  simp only [Pool.rated,pool,raisePrice,price,fee,bill,tax,Complex.norm_real,
    Real.norm_eq_abs,show Jacobi.z (0 : Site n → ℤ) = 0 by funext; simp [Jacobi.z]]
  have h₀ : mass (0 : Face n) = 0 := by simp [mass]
  rw [h₀,mul_zero,sub_zero]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hb (weight_nonneg _))) (abs_nonneg _))
    (by positivity) (mul_nonneg (sq_nonneg _) (pow_nonneg hp _))

end Circuit

end Seed
end Plaquette
