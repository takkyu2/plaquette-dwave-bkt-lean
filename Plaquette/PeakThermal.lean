module

public import Plaquette.PeakLow
public import Plaquette.Upper
public import Plaquette.WaveDecay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The full matrix of d-wave correlations is real symmetric in the canonical and unrestricted traces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  (G : Cell P I E) (v : Copy m → Fin 4 → P) (j : ℕ → Option ℕ) (β : ℝ)

def correlation (n : ℕ) :=
  normalize (fun (x : Site n) i y l => corr G (j n) β (v i) (v l) x y)

theorem thermal_pair {ι : Type} [DecidableEq ι] [Fintype ι] {H : Op ι}
    (hh : H.IsSymm) (k : Option ℕ) (A B : Op ι) :
    thermal k H β (A * Bᵀ) = thermal k H β (B * Aᵀ) := by
  have he (Y : Op ι) : (block k Y)ᵀ = block k Yᵀ := rfl
  have hx := trace_transpose (NormedSpace.exp ((-β) • block k H) * block k (A * Bᵀ))
  rw [transpose_mul,he,transpose_mul,transpose_transpose,← Matrix.exp_transpose,transpose_smul,
    (block_symm k hh).eq,trace_mul_comm] at hx
  exact congrArg (fun x => x / Z k H β) hx.symm

theorem transpose_corr (x : Site n) (i : Copy m) (y : Site n) (l : Copy m) :
    corr G (j n) β (v i) (v l) x y = corr G (j n) β (v l) (v i) y x := by
  exact thermal_pair β (H_symm G n) _ _ _

theorem correlation_symm (n : ℕ) : (correlation G v j β n).IsSymm :=
  norm_symm (transpose_corr G v j β)

theorem peaks : ∃ r : ℕ → ℝ, ∀ n, Peak (correlation G v j β n) (r n) := by
  have hn : Nonempty (Copy m) := ⟨false,0⟩
  exact Classical.axiomOfChoice (fun n => peak_exists (correlation_symm G v j β n))

variable {G v j β}
theorem thermal_cold {K r : ℝ} (h : Peak (correlation G v j β n) r)
    (hv : valid (Mode n P) (j n)) (hb : 0 < β) (hn : 2048 ≤ n)
    (hK : 1 ≤ K)
    (hc : ∀ x y : Site n, x ≠ y → ∀ i l,
      SpinWave.Power K (R (x-y)) (corr G (j n) β (v i) (v l) x y)) :
    (side n:ℝ)^(2-SpinWave.eta K)/1024 ≤ r ∧ r ≤ 8*(side n:ℝ)^(2-SpinWave.eta K) := by
  have hi : 0 < SpinWave.eta K := SpinWave.eta_pos (by linarith)
  have he : SpinWave.eta K ≤ 1 := by
    unfold SpinWave.eta
    rw [div_le_iff₀ (by have := Real.pi_pos;positivity),one_mul]
    nlinarith [Real.pi_gt_three]
  have h₁ (x : Site n) (i l : Copy m) := corr_le_one G hv hb.le (v i) (v l) x x
  have hm : Nonempty (Copy m) := ⟨false,0⟩
  constructor
  · refine critical_lower h hi.le he hn h₁ ?_
    intro x i y l hxy
    rw [Height.reverse_dist]
    exact (hc x y hxy i l).1
  refine (le_abs_self _).trans (critical_bound h (correlation_symm ..) he ?_)
  intro x i y l
  by_cases hxy : x = y
  · subst y
    simpa only [sub_self,R_zero,Nat.cast_zero,add_zero,Real.one_rpow] using h₁ x i l
  rw [Height.reverse_dist]
  have hp := hc x y hxy i l
  rw [abs_of_pos hp.pos]
  exact hp.2.trans (mul_le_of_le_one_left (by positivity) (by norm_num))

end PairScale
end Plaquette
