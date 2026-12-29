module

public import Plaquette.WireCast
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Euclidean operator norm is preserved by realification. Remove arbitrary continuity constants by Gram iteration. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

omit [Fintype κ] [DecidableEq κ] in
theorem repeat_sq (x y : κ → ℝ) (p : κ → κ) (hx : ∀ i, x (p i) = (x i)^2)
    (hy : ∀ i, y (p i) = (y i)^2) (hm : ∀ i, 0 ≤ y i)
    (c : ℝ) (bound : ∀ i, x i ≤ c * y i) (i : κ) : x i ≤ y i := by
  by_contra! hi
  have hp : 0 < y i := lt_of_le_of_ne (hm _) (fun h => by
    have he := bound i
    rw [← h,mul_zero] at he;linarith)
  let k := x i/y i
  have hk : 1 < k := (one_lt_div hp).mpr hi
  have hh (j : ℕ) : ∃ t, 0 < y t ∧ k^(j+1)*y t ≤ x t := by
    induction j with
    | zero => exact ⟨i,hp,by simp [k,hp.ne']⟩
    | succ j ih =>
      obtain ⟨t,ht,he⟩ := ih
      refine ⟨p t,by rw [hy];positivity,?_⟩
      rw [hx,hy]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le (by omega)) (sq_nonneg _)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt c hk
  obtain ⟨t,ht,he⟩ := hh j
  exact (hj.trans_le (pow_le_pow_right₀ hk.le (Nat.le_succ j))).not_ge
    ((mul_le_mul_iff_left₀ ht).mp (he.trans (bound t)))

theorem gram (X : CM κ) : ‖Xᴴ * X‖ = ‖X‖^2 :=
  (Matrix.l2_opNorm_conjTranspose_mul_self X).trans (sq _).symm

theorem tint_short (X : Sq κ) : ‖tint κ X‖ ≤ ‖X‖ := by
  let L := (tint κ).toLinearMap.toContinuousLinearMap
  exact repeat_sq (fun Y => ‖tint κ Y‖) (fun Y => ‖Y‖) (fun Y => Yᵀ*Y)
    (fun Y => by rw [map_mul,← tint_adjoint,gram]) gram_norm
    (fun _ => norm_nonneg _) ‖L‖ (fun Y => L.le_opNorm Y) X

theorem double_norm (X : CM κ) : ‖double κ X‖ = ‖X‖ := by
  have h (Y : CM κ) : ‖double κ (Yᴴ * Y)‖ = ‖double κ Y‖^2 := by
    rw [map_mul,← double_adjoint,gram_norm]
  apply le_antisymm
  · let L := (double κ).toLinearMap.toContinuousLinearMap
    exact repeat_sq (fun Y => ‖double κ Y‖) (fun Y => ‖Y‖) (fun Y => Yᴴ*Y) h gram
      (fun _ => norm_nonneg _) ‖L‖ (fun Y => L.le_opNorm Y) X
  obtain ⟨F,hF⟩ := (double κ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (double_injective κ))
  let L := F.toContinuousLinearMap
  refine repeat_sq (fun Y => ‖Y‖) (fun Y => ‖double κ Y‖) (fun Y => Yᴴ*Y) gram h
    (fun _ => norm_nonneg _) ‖L‖ (fun Y => ?_) X
  have he : L (double κ Y) = Y := DFunLike.congr_fun hF Y
  exact (congrArg norm he.symm).trans_le (L.le_opNorm _)

theorem exp_price (X : CM κ) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [← double_norm, double_exp,← double_norm X]
  simpa only [one_smul,mul_one] using exponential_cost (X:=double κ X) (zero_le_one' ℝ)

end Wire

end Cellar
end Plaquette
