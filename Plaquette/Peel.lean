module

public import Plaquette.PoleScale
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Elementary one-variable holomorphic division. A disk of bounded values controls the first three divided differences. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height


open Metric
variable {P : ℂ → ℂ} {M r : ℝ}

def peel (P : ℂ → ℂ) := dslope P 0

theorem entire_peel (h : Differentiable ℂ P) : Differentiable ℂ (peel P) :=
  fun t => ((h.analyticAt t).dslope 0).differentiableAt

theorem peel_deriv (P : ℂ → ℂ) : peel P 0 = deriv P 0 := dslope_same ..

theorem peel_eq (P : ℂ → ℂ) (z : ℂ) : z*peel P z = P z-P 0 := by
  simpa only [peel,sub_zero,smul_eq_mul] using sub_smul_dslope P 0 z

def InDisk (P : ℂ → ℂ) (r M : ℝ) :=
  Differentiable ℂ P ∧ ∀ t : ℂ, ‖t‖ ≤ r → ‖P t‖ ≤ M

theorem InDisk.origin (h : InDisk P r M) (hr : 0 < r) : ‖P 0‖ ≤ M :=
  h.2 0 (by simpa using hr.le)

theorem InDisk.less (h : InDisk P r M) (hr : 0 < r) :
    InDisk (peel P) r (2*M/r) := by
  refine ⟨entire_peel h.1,fun t ht => ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=Metric.ball (0:ℂ) r) isBounded_ball (entire_peel h.1).diffContOnCl
  · intro z hz
    have he : ‖z‖ = r := by simpa [Metric.mem_sphere] using frontier_ball_subset_sphere hz
    rw [le_div_iff₀ hr,mul_comm,← he,← norm_mul,peel_eq]
    exact (norm_sub_le ..).trans ((add_le_add (h.2 z he.le) (h.origin hr)).trans_eq
      (two_mul _).symm)
  rw [closure_ball _ hr.ne',mem_closedBall,dist_zero_right]
  exact ht

theorem peel_twice (h : Differentiable ℂ P) :
    peel (peel P) 0 = deriv (deriv P) 0 / 2 := by
  have hd := entire_peel h
  have he : deriv P = fun z => peel P z + z*deriv (peel P) z := by
    funext z
    have hh : HasDerivAt (fun t => t*peel P t) (1*peel P z + z*deriv (peel P) z) z :=
      (hasDerivAt_id' z).mul (hd z).hasDerivAt
    simp only [peel_eq,one_mul] at hh
    exact ((h z).hasDerivAt.sub_const _).unique hh
  have hh : HasDerivAt (deriv P) (deriv (peel P) 0 +
      (1*deriv (peel P) 0 + 0*deriv (deriv (peel P)) 0)) 0 := by
    rw [he]
    exact (hd 0).hasDerivAt.add ((hasDerivAt_id' _).mul (hd.deriv 0).hasDerivAt)
  rw [peel_deriv,hh.deriv]
  ring

end Test
end Plaquette
