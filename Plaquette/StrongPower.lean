module

public import Plaquette.StrongGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A power-law correlation upper bound uniform at the exchange temperature scale of the subdivided four-site array. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

def exponent (p : ℝ) := 1 / (32 * (1+p))

theorem exp_pos {p : ℝ} (hp : 0 ≤ p) : 0 < exponent p := by
  unfold exponent
  positivity

variable {n r m q : ℕ} {p U d g lam μ β : ℝ} {l : Local.Levels}

theorem optimal {a : ℝ} (hp : 0 ≤ p) {x y : Site n}
    (h : ∀ v : Site n → ℝ, (∀ j, |gradient v j| ≤ 1) →
      a ≤ Real.exp (energy v * p + (2 * v x + -(2 * v y)))) :
    a ≤ (1 + (R (y-x) : ℝ)) ^ (-exponent p) := by
  let t := 2 * exponent p
  have he := exp_pos hp
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := by unfold t exponent; field_simp; linarith
  have hc : 8 * p * t ≤ 1 := by unfold t exponent; field_simp; linarith
  let f := shellField (n := n) (R (y-x)) t
  have hg : ∀ j, |gradient (fun z => f (z-x)) j| ≤ 1 := by
    intro j
    rw [grad_shift]
    exact shell_bound _ ht hu _
  refine (h _ hg).trans ?_
  rw [energy_shift,sub_self,Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  have hE := mul_le_mul_of_nonneg_right (shell_energy n (R (y-x)) t) hp
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg ht (harmonic_nonneg (R (y-x))))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log (R (y-x))) he.le
  have h₃ := shell_height t (y-x)
  unfold f t at *
  linarith only [hE,h₁,h₂,h₃]

theorem strong_upper (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (r m q : ℕ) (g lam μ : ℝ)
    (hp : pCost r m q g lam (Local.mu l.X l.Y - μ) β ≤ p)
    (u w : Fin 4 → Orb r m) (x y : Site n) :
    |corr (model r m q U d g lam μ) none β u w x y| ≤
      (1 + (R (y-x) : ℝ)) ^ (-exponent p) := by
  have h₀ := pCost_nonneg hβ r m q g lam (Local.mu l.X l.Y - μ)
  let : Nonempty (Sector (Modes n r m) none) := ⟨∅, Or.inl rfl⟩
  let c := model r m q U d g lam μ
  apply optimal (h₀.trans hp)
  intro v hv
  have hI := (observable_bound u w x y).restrict (e := (Subtype.val :
    Sector (Modes n r m) none → _)) Subtype.val_injective
  have hS := ((pair_shift v u x).mul (pair_shift v w y).transpose).block none
  refine (insertion_cost ((block_symm none (H_symm c n)).smul (-β)) hI hS
    (gauge_pressure h hβ r m q g lam μ v hv)).trans ?_
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hp
    (by unfold energy; positivity)) le_rfl)

end Square
end Plaquette
