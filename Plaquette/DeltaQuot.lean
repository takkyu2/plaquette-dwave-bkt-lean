module

public import Plaquette.DeltaMate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extract ratios at a prescribed number and remove the chemical shift exactly. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

open Track Cloud
open Flux hiding angle
set_option synthInstance.maxSize 4096
variable (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (w : Winding)
  (s : AnglesR) (t : ℝ)

def quotient (c : Cell P I E) (β : ℝ) (κ : Option ℕ) (X : Op (Mode n P)) (w : Winding) :=
  record c κ β (block κ X) w / record c κ β (1:RealOp P n κ) 0

variable (κ : Option ℕ) (hv : valid (Mode n P) κ)

include hv in
theorem at_unit :
    quotient c β κ (1:Op (Mode n P)) w = closedRatio c κ β n w := by
  rw [quotient,identity,closedRatio,emptyW,Harmonic.joint,Harmonic.joint,div_div_div_cancel_right₀ (Z_pos _ hv _).ne']

include hv in
theorem at_pair (u v : Fin 4 → P) (x y : Site n) :
    quotient c β κ (observable u v x y) w = pairRatio c κ β u v x y w := by
  rw [quotient,pairRatio,pairW,emptyW,Harmonic.joint,Harmonic.joint,div_div_div_cancel_right₀ (Z_pos _ hv _).ne']

theorem Offset.same {c d : Cell P I E} {a : ℝ} (h : Offset c d a)
    (hk : k ∈ counts (Mode n P)) :
    quotient d β (some k) X w = quotient c β (some k) X w := by
  have he (Y : RealOp P n (some k)) (o : Winding) :
      record d (some k) β Y o = Real.exp (β*a*k)*record c (some k) β Y o := by
    simpa only [piece_full] using h.money β hk Y false o
  rw [quotient,quotient,he,he,mul_div_mul_left _ _ (Real.exp_pos _).ne']

open Brook
theorem by_fourier (hk : k ∈ counts (Mode n P)) :
    pool (wave (jet c β X false w) k) Real.pi /
      pool (wave (jet c β (1:Op (Mode n P)) false 0) k) Real.pi =
        (quotient c β (some k) X w:ℂ) := by
  unfold jet
  rw [extract _ _ hk,extract _ _ hk,mul_div_mul_left _ _ (by
    exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity))]
  simp only [value,piece_full,identity,quotient,Complex.ofReal_div]

theorem by_zero :
    jet c β X false w 0 / jet c β (1:Op (Mode n P)) false 0 0 =
      (quotient c β none X w:ℂ) := by
  rw [origin,origin,piece_full,piece_full,identity,quotient,Complex.ofReal_div]

end Bank
end Plaquette
