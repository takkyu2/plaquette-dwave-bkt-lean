module

public import Plaquette.MolSillControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Exponential control in all admissible count sectors at a uniform scaled temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Filter Topology
variable {u : ℕ}

theorem card_mode (n r m : ℕ) :
    Fintype.card (Modes n r m) = 2 * (7 * (2*(m+1)) * (2*r+1)) * side n ^ 2 := by
  rw [Fintype.card_prod, card_site, Fintype.card_prod, Molecule.card_orb, Fintype.card_bool]
  ring

theorem enough_boxes (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β : ℝ) :
    ∀ᶠ n in atTop, Enough c β n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (2 * Charge.ceiling (Charge.Ladder.rateAt c β) ^ 3)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine hN.trans ?_
  unfold Charge.count
  rw [card_mode]
  norm_cast
  exact hn.trans ((by unfold side;omega : n ≤ side n).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))))

open Net

theorem fixed (h : Cheap P r m c) (h₀ : P.γ = 0) (hβ : 0 ≤ β)
    (hb : β*P.g^2 ≤ hotScale r m) :
    ∀ᶠ n in atTop, ∀ u : ℕ, Band n r m u → valid (Modes n r m) (some u) →
      control (hub P r m c) n (some u) β := by
  filter_upwards [enough_boxes (hub P r m c) β] with n hn u hu hk
  rcases le_total β (startTime r m) with ht|ht
  · apply elementary_control _ _ _ hβ
    have hu : β*P.g*reachCost r m ≤ 1 := by
      have he := (mul_le_mul_of_nonneg_right ht
        (mul_nonneg hβ (sq_nonneg (P.g*reachCost r m)))).trans (bound_time hb hβ)
      nlinarith only [he,sq_nonneg (β*P.g*reachCost r m - 1)]
    have hv := mul_le_mul_of_nonneg_left h.budget_bound hβ
    have hr := mul_le_mul_of_nonneg_left (enlarged_le r m) (mul_nonneg hβ h.pos)
    unfold Net.hot
    unfold enlarged at hr
    linarith only [hu,hv,hr,mul_nonneg hβ (budget_nonneg (hub P r m c))]
  exact standard h h₀ ht hb hn hk hu

end Alcove
end Mol
end Plaquette
