module

public import Plaquette.SillTime
public import Plaquette.ScalarOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Normal-phase control in every allowed sector at every sufficiently large volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Filter Topology
theorem fixed (h : Matches l U d) (hl : |lam| ≤ 11/10) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hb : β*g^2 ≤ threshold r m q) (μ : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℕ, Band n r m u → valid (Modes n r m) (some u) →
      control (model r m q U d g lam μ) n (some u) β := by
  have hb' := mul_nonneg hβ (sq_nonneg g)
  obtain ⟨h₁,h₂⟩ := small_scale hb hb'
  filter_upwards [enough_boxes (model r m q U d g lam (crossAt l)) β] with n hn u hu hk
  rcases le_total β 2097152 with ht|ht
  · apply elementary_control _ _ _ hβ
    have hv := mul_le_mul_of_nonneg_left (budget_vs_size r m q U d μ hl hg) hβ
    have hm := mul_le_mul ht h₂ (mul_nonneg hb' (sq_nonneg _)) (by norm_num)
    unfold Net.hot
    nlinarith [sq_nonneg (β*g*sizeCost r m q - 1)]
  have he : Bank.Offset (model r m q U d g lam (crossAt l)) (model r m q U d g lam μ)
      (μ-crossAt l) := offset_model r m q U d g lam (crossAt l) μ
  intro x s w a hw ho ha
  exact he.normal (standard h (mild ht hg hl hb) hn hk hu) hw ho ha

end Alcove
end Plaquette
