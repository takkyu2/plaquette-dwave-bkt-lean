module

public import Plaquette.Motion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Semiconvexity of the log partition function in the true pair angle
and a majorant on a complex strip, both uniform in the size of the torus. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Flux
set_option synthInstance.maxSize 4096
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (β : ℝ) (i : Bool)

theorem real_pos (t : ℝ) : 0 < realZ c n β i t :=
  phaseZ_pos c n none β i (by intro j e; contradiction) t

theorem log_split (t : ℝ) :
    Real.log (exp ((-β) • realH c n i t)).trace =
    Real.log 2 + Real.log (realZ c n β i t) := by
  rw [logtrace,Real.log_mul (by norm_num) (real_pos _ _ _ _ _).ne']

theorem shell_zero (t : ℝ) : shell c n i t 0 = realH c n i t := by
  simp [shell,realH]

end Flux
namespace Square
open Flux
set_option synthInstance.maxSize 4096

variable {U d β : ℝ} {l : Local.Levels}

theorem semiconvex (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (n r m q : ℕ) (g lam μ : ℝ) (i : Bool) (t s : ℝ) :
    let c := model r m q U d g lam μ
    let z := realZ c n β i
    2 * Real.log (z t) - Real.log (z (t+s)) - Real.log (z (t-s)) ≤
      (s^2/2) * pCost r m q g lam (Local.mu l.X l.Y - μ) β := by
  intro c z
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have hk := log_mid ((symm_real c n i t).smul (-β))
    ((symm_real c n i (t+s)).smul (-β)) ((symm_real c n i (t-s)).smul (-β))
  rw [log_split,log_split,log_split,← smul_add,← smul_add,← smul_sub,real_diff] at hk
  have ha := cost_sum h hβ n r m q g lam μ i t s
    (by norm_num : |(0:ℝ)| ≤ 4) (u := fun e => 2 - 2 * Real.cos (s*weight i e))
      (fun _ => cos_loss2 _)
  dsimp only at ha
  rw [shell_zero] at ha
  refine le_trans ?_ (hk.trans ha)
  unfold z
  apply le_of_eq; ring

theorem strip (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (n r m q : ℕ) (g lam μ : ℝ) (i : Bool) {z : ℂ} (hz : |z.im| ≤ 4) :
    let c := model r m q U d g lam μ
    let p := pCost r m q g lam (Local.mu l.X l.Y - μ) β
    ‖phaseZ c n none β i z‖ ≤ Real.exp ((z.im^2/2) * p) * (2 * realZ c n β i z.re) := by
  intro c p
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  rw [← logtrace]
  refine (majorant _ _ _ _ _).trans
    (Gibbs.endpoint ((symm_shell c n i z.re z.im).smul (-β))
      ((symm_real c n i z.re).smul (-β)) ?_)
  rw [← smul_sub,shell_diff]
  refine cost_sum h hβ n r m q g lam μ i z.re z.im hz ?_
  intro e
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  exact cosh_loss (small hz i e)

end Square
end Plaquette
