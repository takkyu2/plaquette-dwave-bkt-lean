module

public import Plaquette.SillControl
public import Plaquette.SillOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! The grand-canonical exchange-scale threshold also works at fixed electron count. -/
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
variable {u : ℕ}

theorem enough_boxes (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (β : ℝ) :
    ∀ᶠ n in atTop, Enough c β n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (2 * Charge.ceiling (Charge.Ladder.rateAt c β) ^ 3)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine hN.trans ?_
  unfold Charge.count
  rw [card_mode]
  norm_cast
  exact hn.trans ((by unfold side;omega : n ≤ side n).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem mild (ht : 2097152 ≤ β) (hg : 0 ≤ g) (hl : |lam| ≤ 11/10)
    (hb : β*g^2 ≤ threshold r m q) : Mild β (contact r m q g lam 0) := by
  have hβ : 0 ≤ β := by linarith
  have he := contact_mono r m q
    (show |lam| ≤ |(11:ℝ)/10| by rw [abs_of_pos (by norm_num : (0:ℝ)<11/10)]; exact hl)
    (show |(0:ℝ)| ≤ |(148:ℝ)| by norm_num)
  have hs := scale_identity r m q g lam 0
  rw [abs_of_nonneg hg,zero_mul] at hs
  have hm : contact r m q g lam 0 ≤ g * sizeCost r m q :=
    hs.le.trans (mul_le_mul_of_nonneg_left he hg)
  refine ⟨ht,?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (contact_nonneg ..) hm 2) hβ).trans ?_
  rw [mul_pow,← mul_assoc]
  exact (small_scale hb (mul_nonneg hβ (sq_nonneg _))).2

end Alcove
end Plaquette
