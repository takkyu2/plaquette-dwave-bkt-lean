module

public import Plaquette.CrownCharge
public import Plaquette.CrownTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Moving one test power to the left and replacing an adjacent factor in the thermal state. -/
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

variable {ν : Double J →ₗ[ℝ] ℝ} [Nonempty J]

omit [Nonempty J] in
theorem right_test (h : Law ν) (hx : ‖X‖ ≤ 1) (hb : rms ν (B - a • Y) ≤ ε) :
    |ν (X*B) - a*ν (X*Y)| ≤ ε := by
  have hm := (rms_apply h _).trans ((rms_left h ..).trans (mul_le_mul hx hb
    (rms_nn ..) zero_le_one))
  rwa [mul_sub,Matrix.mul_smul,map_sub,map_smul,smul_eq_mul,one_mul] at hm

theorem move_power (h : Law ν) (hx : ‖X‖ ≤ 1) (hb : Simple B) (d : Bool) (n : ℕ) :
    |ν (X*B*key J d^n) - ν (X*key J d^n*B)| ≤ n*(2/pop J) := by
  have hh := (h.bound _).trans (product_le hx (hb.power J d n))
  rw [lie,mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,map_sub,one_mul] at hh
  exact hh

theorem Setting.next_key (h : Setting t q w r γ) (hx : ‖X‖ ≤ 1) (c d : Bool) (n : ℕ) :
    |law J t q γ (X*key J d^n*group J c (Crown.ladder d)) -
       law J t q γ (X*key J d^(n+1))| ≤ 4*delay (pop J) := by
  have hh := right_test (law_ok J t q γ) (X:=X*key J d^n)
    (by simpa using product_le hx (key_size J d n)) (a:=1) (Y:=key J d)
    (B:=group J c (Crown.ladder d)) (ε:=width (pop J)) (by rw [one_smul];exact h.ladder J c d)
  rw [pow_succ,← Matrix.mul_assoc X (key J d^n),← one_mul (law _ _ _ _ (_*_ *key J d))]
  exact hh.trans (by unfold delay;linarith [width_nn (pop J),one_div_pos.mpr (pop_pos J)])

theorem Setting.prev_key (h : Setting t q w r γ) (hx : ‖X‖ ≤ 1) (c d : Bool) (n : ℕ) :
    |law J t q γ (X*key J (!d)^(n+1)*group J c (Crown.ladder d)) -
      r^2*law J t q γ (X*key J (!d)^n)| ≤ 4*delay (pop J) := by
  have hh := right_test (law_ok J t q γ)
    (X:=X*key J (!d)^n) (by simpa using product_le hx (key_size J (!d) n))
    (h.cancel J c d)
  rw [pow_succ,← Matrix.mul_assoc X,Matrix.mul_assoc (X*_)]
  rwa [mul_one] at hh

end Crown
end Plaquette
