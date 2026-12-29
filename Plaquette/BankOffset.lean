module

public import Plaquette.BankPot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Boltzmann factor for a scalar offset in every winding class with either current selection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable {c d : Cell P I E} {a : ℝ} (β : ℝ) (z : LinkField n)

namespace Offset
variable (h : Offset c d a)
include h

theorem shifted (k : ℕ) :
    matrix d β z (some k) = matrix c β z (some k) +
      ((↑(β*a*k):ℂ)) • (1:CM (At (Mode n P) k)) := by
  have he : edgeGen d (some k) β (n:=n) = edgeGen c (some k) β :=
    funext fun _ => by simp [edgeGen,transfer,h.2.2.1]
  rw [matrix,matrix,gen,gen,h.local,he,liftR_add,add_right_comm]
  congr 1
  rw [← Cellar.Wire.tint_agree,map_smul,Cellar.Wire.tint_agree,liftR_one,Complex.coe_smul]

theorem twist (B : RealOp P n (some k)) :
    twin d (some k) β B z = ↑(Real.exp (β*a*k)) * twin c (some k) β B z := by
  rw [twin,twin,linkTrace,linkTrace,← matrix,← matrix]
  rw [h.shifted,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    Cellar.Wire.scalar_exp,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.ofReal_exp]

theorem shift (hk : k ∈ counts (Mode n P)) (B : RealOp P n (some k)) (u : Current n) :
    coeff d (some k) β B u = Real.exp (β*a*k) * coeff c (some k) β B u := by
  have hp : Laurent (twin d (some k) β B)
      (fun u => ↑(Real.exp (β*a*k)*coeff c (some k) β B u)) := by
    intro z
    rw [h.twist]
    refine ((electronic c _ β (charge_ok hk) B z).mul_left _).congr_fun fun _ => ?_
    simp only [Complex.ofReal_mul];ring
  exact Complex.ofReal_inj.mp (congrFun ((electronic d _ β (charge_ok hk) B).unique hp) u)

open scoped Classical in
theorem money (hk : k ∈ counts (Mode n P)) (B : RealOp P n (some k)) (b : Bool) (w : Winding) :
    piece d (some k) β B b w = Real.exp (β*a*k) * piece c (some k) β B b w := by
  rw [piece,piece,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [selectCoeff,h.shift _ hk,mul_ite,mul_zero]

end Offset

end Bank
end Plaquette
