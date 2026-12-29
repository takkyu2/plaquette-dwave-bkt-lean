module

public import Plaquette.BirchLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control at one fixed time implies a bound for all temperatures on a small disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

variable [Nonempty ι] {M P : CM ι} {s K : ℝ}

omit [Nonempty ι] in
theorem fixed (hm : M*P = 0) (s : ℝ) :
    exp (s • M) * P = P := by
  have h : SemiconjBy P 0 (s • M) := by
    rw [SemiconjBy,mul_zero,smul_mul_assoc,hm,smul_zero]
  simpa only [SemiconjBy,exp_zero,mul_one] using (show exp (s • M)*P = P*exp (0:CM ι) from Eq.symm h.exp_right)

theorem powers (hm : M*P = 0) (hp : ‖P‖ ≤ K) (hk : 1 ≤ K)
    (hu : ‖exp (s • M)-P‖ ≤ 1/2) (n : ℕ) : ‖exp (s • M)^n‖ ≤ 2*K := by
  have hfix : ∀ m : ℕ, exp (s • M)^m * P = P := by
    intro m
    induction m with
    | zero => simp
    | succ i ih => rw [pow_succ,mul_assoc,fixed hm,ih]
  induction n with
  | zero => rw [pow_zero,norm_one];linarith
  | succ n ih =>
    have he : exp (s • M)^(n+1) = P + exp (s • M)^n * (exp (s • M)-P) := by
      rw [pow_succ,mul_sub,hfix,add_sub_cancel]
    rw [he]
    refine (norm_add_le ..).trans ((add_le_add hp ((norm_mul_le ..).trans
      (mul_le_mul ih hu (norm_nonneg _) (by linarith)))).trans ?_)
    linarith

theorem split_time (hs : 0 < s) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n : ℕ, ∃ t ∈ Set.Icc (0:ℝ) s, β = n*s+t := by
  let n := ⌊β/s⌋₊
  have h : (n:ℝ) * s ≤ β := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hβ hs.le))
  have h' : β < ((n:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  exact ⟨n,β-n*s,⟨sub_nonneg.mpr h,by linarith⟩,by ring⟩

end Birch
end Plaquette
