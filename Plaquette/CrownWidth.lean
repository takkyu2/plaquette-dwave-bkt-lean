module

public import Plaquette.CrownSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The same vanishing error works for every allowed exchange and population imbalance. -/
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

theorem shrink_width : Tendsto width atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℝ => Real.log (m+1) / m) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right (f:=fun x : ℝ => x) atTop 1 tendsto_id)
    simpa [Function.comp_def] using ht
  have ht := (((hh.const_mul 4).add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul
    (2*((728:ℝ)+1)))).const_mul 40).sqrt
  unfold width
  simpa only [excess,add_mul,div_eq_mul_inv,mul_zero,zero_add,Real.sqrt_zero,mul_assoc]
    using ht

structure Concentrated (J : Type) [Fintype J] [DecidableEq J]
    (m : Double J →ₗ[ℝ] ℝ) (w γ ε : ℝ) : Prop where
  lift : rms m (liftDiff J) ≤ ε
  reverse : rms m (liftDiff J)ᵀ ≤ ε
  sum : rms m (axSum J γ) ≤ ε
  diff : rms m (axDiff J) ≤ ε
  both : ∀ b, rms m (away J b w) ≤ ε

variable (J) [Nonempty J]
theorem Setting.tight (h : Setting t q w r γ) :
    Concentrated J (law J t q γ) w γ (width (pop J)) := by
  have hn (A) : 0 ≤ law J t q γ (square A) := (law_ok J t q γ).square _
  have h1 := hn (liftDiff J)
  have h2 := hn (liftDiff J)ᵀ
  have h3 := hn (axSum J γ)
  have h4 := hn (axDiff J)
  have h5 := hn (away J false w)
  have h6 := hn (away J true w)
  have hh := h.pieces J
  dsimp only at hh
  refine ⟨?_,?_,?_,?_,fun b => ?_⟩
  all_goals
    apply le_of_sq_le_sq _ (width_nn _)
    rw [rms_sq (law_ok J t q γ)]
  all_goals first | linarith only [h1,h2,h3,h4,h5,h6,hh] | cases b <;> linarith only [h1,h2,h3,h4,h5,h6,hh]

end Crown
end Plaquette
