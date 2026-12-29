module

public import Plaquette.SillUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponentiating the restricted matrices gives the conditional pressure and expectations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Bank
namespace Alcove
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℕ}
    {K X Y : Sq (Full ι × Bool)}

theorem cut_heat (h : Commute (floorP ι k) K) : cut k (exp K) = exp (cut k K) := by
  have he (l : ℕ) : cut k (K^l) = (cut k K)^l := by
    induction l with
    | zero =>
      ext i j
      rw [pow_zero,pow_zero,cut,submatrix_apply,Matrix.one_apply,Matrix.one_apply]
      simp only [inject.eq_iff]
    | succ l ih => rw [pow_succ,pow_succ,cut_mul (h.pow_right l),ih]
  ext i u
  refine HasSum.unique ?_ (exp_series_entry (cut k K) i u)
  simp_rw [← he]
  exact exp_series_entry K (enter i) (enter u)

theorem cut_mass (h : Commute (floorP ι k) K) :
    mass K (floorP ι k) = (exp (cut k K)).trace := by
  rw [mass,cut_trace,cut_heat h]

theorem cut_avg (h : Commute (floorP ι k) K) (X : Sq (Full ι × Bool)) :
    mean K (floorP ι k) X = Gibbs.avg (cut k K) (cut k X) := by
  change (exp K * (floorP ι k * X)).trace / mass K (floorP ι k) =
    (exp (cut k K) * cut k X).trace / (exp (cut k K)).trace
  rw [cut_mass h,← mul_assoc,← h.exp_right.eq,mul_assoc,trace_mul_comm,cut_trace,
    cut_mul h.exp_right,cut_heat h]

omit [Fintype ι] in
theorem cut_symm (k : ℕ) (h : K.IsSymm) : (cut k K).IsSymm :=
  Matrix.ext fun i j => congrFun (congrFun h.eq (enter i)) (enter j)

theorem cut_pos (h : Commute (floorP ι k) K) (hs : K.IsSymm) (hk : valid ι (some k)) :
    0 < mass K (floorP ι k) := by
  let : Nonempty (At ι k) := sector_nonempty hk
  rw [cut_mass h]
  exact exp_trace_pos (cut_symm k hs)

theorem at_end (h : Commute (floorP ι k) K) (hs : K.IsSymm) (hx : X.IsSymm)
    (hk : valid ι (some k)) {c : ℝ} (he : mean K (floorP ι k) (K-X) ≤ c) :
    (exp (cut k K)).trace ≤ Real.exp c * (exp (cut k X)).trace := by
  let : Nonempty (At ι k) := sector_nonempty hk
  rw [cut_avg h] at he
  exact Gibbs.endpoint (cut_symm _ hs) (cut_symm _ hx) he

end Alcove
end Plaquette
