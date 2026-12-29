module

public import Plaquette.CrownAmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Powers of a single transverse component carry definite nonzero charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

variable {X Y : Sq κ}
omit [DecidableEq κ] in
theorem bracket_scale (hx : lie A X = a • X) (hy : lie A Y = b • Y) :
    lie A (X*Y) = (a+b) • (X*Y) := by
  rw [lie_mul,hx,hy,Matrix.smul_mul,Matrix.mul_smul,add_smul]

theorem charge_pow (hx : lie A X = a • X) (l : ℕ) :
    lie A (X^l) = (l*a) • (X^l) := by
  induction l with
  | zero => simp [lie]
  | succ l ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul];exact bracket_scale ih hx

variable (J) [Nonempty J] {X : Double J}
theorem key_size (d : Bool) (l : ℕ) : ‖key J d ^ l‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (key_simple J d).norm)

theorem charged (t q γ : ℝ) (d : Bool) (l : ℕ) :
    law J t q γ (key J d ^ l) = if (l:ℤ)*degree d = 0 then 1 else 0 := by
  by_cases hl : (l:ℤ)*degree d = 0
  · rw [ite_eq_left hl]
    have h : l = 0 := by cases d <;> simpa [degree] using hl
    rw [h,pow_zero,(law_ok ..).one]
  rw [ite_eq_right hl]
  have ht : (l:ℝ)*(degree d:ℝ) ≠ 0 := by exact_mod_cast hl
  have hh := ward (conservation J t q γ) (key J d ^ l)
  rw [key,charge_pow (balance_ladder J false d),map_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left ht

theorem Simple.power (hx : Simple X) (d : Bool) (l : ℕ) :
    ‖lie X (key J d ^ l)‖ ≤ l*(2/pop J) := by
  induction l with
  | zero => simp [lie]
  | succ l ih =>
    rw [pow_succ,lie_mul]
    exact (plus_cap (product_le ih (key_simple J d).norm) (product_le
      (key_size J d l) (hx.comm (key_simple J d)))).trans_eq (by push_cast;ring)

end Crown
end Plaquette
