module

public import Plaquette.CrownFieldAvg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two identical spin groups. A trial exponent has exactly factorized moments between the groups. -/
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

open scoped Kronecker

def wing (b : Bool) : Sq κ →ₐ[ℝ] Sq (κ × κ) :=
  if b then Mirror.padRight else Plaquette.pad κ
def twin (A : Sq κ) := wing false A + wing true A

theorem wing_comm (A R : Sq κ) : Commute (wing false A) (wing true R) :=
  Mirror.pair_commute A R

theorem wing_tr (b : Bool) (A : Sq κ) : (wing b A)ᵀ = wing b Aᵀ := by
  cases b
  · exact (pad_transpose _ _).symm
  change ((1:Sq κ) ⊗ₖ A)ᵀ = (1:Sq κ) ⊗ₖ Aᵀ
  rw [← kroneckerMap_transpose,transpose_one]

theorem twin_sym (ha : A.IsSymm) : (twin A).IsSymm := by
  rw [IsSymm,twin,transpose_add,wing_tr,wing_tr,ha.eq]

theorem twin_exp (A : Sq κ) : exp (twin A) = exp A ⊗ₖ exp A :=
  Mirror.split_exp A A
theorem twin_trace (A : Sq κ) : (exp (twin A)).trace = (exp A).trace^2 := by
  rw [twin_exp,trace_kronecker,sq]

def Pays (A X : Sq κ) (x : ℝ) := (exp A * X).trace = x * (exp A).trace

theorem pays_one (A : Sq κ) : Pays A 1 1 := by simp [Pays]
theorem Pays.pair (hx : Pays A X x) (hy : Pays A Y y) :
    Pays (twin A) (wing false X * wing true Y) (x*y) := by
  have he : wing false X * wing true Y = X ⊗ₖ Y := by
    change (X ⊗ₖ (1:Sq κ)) * ((1:Sq κ) ⊗ₖ Y) = _
    rw [← mul_kronecker_mul,mul_one,one_mul]
  rw [Pays,twin_trace,twin_exp,he,← mul_kronecker_mul,trace_kronecker]
  rw [Pays] at hx hy
  rw [hx,hy];ring

theorem Pays.wing (hx : Pays A X x) (b : Bool) : Pays (twin A) (Crown.wing b X) x := by
  cases b
  · simpa only [map_one,mul_one] using hx.pair (pays_one A)
  simpa only [map_one,one_mul] using (pays_one A).pair hx

theorem Pays.gibbs [Nonempty κ] (hx : Pays A X x) (h : A.IsSymm) :
    Gibbs.avg A X = x := by
  change (exp A * X).trace / (exp A).trace = _
  rw [show (exp A * X).trace = _ from hx,mul_div_cancel_right₀ _ (exp_trace_pos h).ne']

theorem Pays.scale (hx : Pays A X x) (y : ℝ) : Pays A (y • X) (y*x) := by
  rw [Pays,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [Pays] at hx
  rw [hx,mul_assoc]

theorem Pays.add (hx : Pays A X x) (hy : Pays A Y y) : Pays A (X+Y) (x+y) := by
  rw [Pays,mul_add,trace_add,add_mul]
  exact congrArg₂ (·+·) hx hy

end Crown
end Plaquette
