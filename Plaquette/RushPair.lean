module

public import Plaquette.RushNumber
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform norm and total CAR variation of every physical four-bond source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

def Pay (s : Bool) (X : CM (Fock ι)) (a b : ℝ) :=
  ‖X‖ ≤ a ∧ variation basic s X ≤ b

variable {U V : CM (Fock ι)} {r : Bool}

theorem Pay.mul (h : Pay s U a b) (k : Pay r V u v) :
    Pay (s ^^ r) (U * V) (a*u) (b*u + a*v) := by
  have hb := (var_nn ..).trans h.2
  have ha := (norm_nonneg _).trans h.1
  exact ⟨(norm_mul_le ..).trans (mul_le_mul h.1 k.1 (norm_nonneg _) ha),
    (var_mul ..).trans (add_le_add (mul_le_mul h.2 k.1 (norm_nonneg _) hb)
      (mul_le_mul h.1 k.2 (var_nn ..) ha))⟩

theorem Pay.add (h : Pay s U a b) (k : Pay s V u v) :
    Pay s (U + V) (a+u) (b+v) :=
  ⟨(norm_add_le ..).trans (add_le_add h.1 k.1),(var_add ..).trans (add_le_add h.2 k.2)⟩

theorem Pay.star (h : Pay s U a b) : Pay s Uᴴ a b := by
  rw [Pay,l2_opNorm_conjTranspose,(basics ι).reflected]
  exact h

theorem Pay.weight (h : Pay s U a b) (z : ℂ) : Pay s (z • U) (‖z‖*a) (‖z‖*b) := by
  rw [Pay,norm_smul,var_scale]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩

theorem Pay.sum {F : J → CM (Fock ι)} (h : ∀ j, Pay s (F j) a b) :
    Pay s (∑ j, F j) (count J * a) (count J * b) := by
  constructor
  · exact (norm_sum_le ..).trans (by simpa [count] using sum_le_sum (s:=(univ : Finset J)) (fun j _ => (h j).1))
  exact (var_sum ..).trans (by simpa [count] using sum_le_sum (s:=(univ : Finset J)) (fun j _ => (h j).2))

theorem pay_cre (i : ι) : Pay true (liftR (create order i)) 1 1 :=
  ⟨basic_norm (i,false),(basics ι).var (i,false)⟩

theorem pay_singlet (x y : Bool → ι) :
    Pay false (liftR (singlet order x y)) 2 4 := by
  rw [singlet,liftR_add,liftR_mul,liftR_mul]
  convert ((pay_cre (x false)).mul (pay_cre (y true))).add
    ((pay_cre (y false)).mul (pay_cre (x true))) using 1 <;> norm_num

theorem pay_d (u : Fin 4 → Bool → ι) : Pay false (liftR (Plaquette.D order u)) 1 2 := by
  have h (i : Fin 4) : Pay false
      (liftR (((-1:ℝ)^i.val) • singlet order (u i) (u (i+1)))) 2 4 := by
    rw [lift_scale]
    simpa [abs_pow] using (pay_singlet (u i) (u (i+1))).weight (↑((-1:ℝ)^i.val))
  rw [Plaquette.D,lift_scale,liftR_sum]
  have hh := (Pay.sum h).weight (↑(1/8:ℝ))
  norm_num [count] at hh ⊢
  exact hh

theorem pay_obs (u v : Fin 4 → P) (x y : Site n) :
    Pay false (liftR (observable u v x y)) 1 4 := by
  rw [observable,liftR_mul,← real_adjoint]
  have h := (pay_d fun i b => (x,u i,b)).mul (pay_d fun i b => (y,v i,b)).star
  norm_num at h
  exact h


end Charge
end Plaquette
