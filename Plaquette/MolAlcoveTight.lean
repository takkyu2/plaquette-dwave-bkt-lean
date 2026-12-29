module

public import Plaquette.MolAlcoveSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Control all sectors reachable by the local relaxation, for each prescribed electron density. -/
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
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

theorem charge_support {K : Sq τ} (h : weights f K j ≠ 0) :
    j ∈ Icc (0:ℤ) (Fintype.card (Modes n r m)) := by
  by_contra hn
  have hz : Charge.Ladder.panel (Modes n r m) j = 0 := by
    rw [Charge.Ladder.panel]
    have he (i : Space n r m) : (i.card:ℤ) ≠ j := by
      intro hh
      apply hn
      rw [← hh]
      exact mem_Icc.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast card_le_univ i⟩
    simp [he]
  exact h (by rw [weights,mass,slice,hz,map_zero,mul_zero,trace_zero])

def Band (n r m : ℕ) (k : ℤ) :=
  6.2 * tiles n r m ≤ k ∧ (k:ℝ) ≤ 7.8 * tiles n r m

theorem bounded [Nonempty τ] (h : Crystal f l U d β b Y) (hy : Y.IsSymm)
    (hm : ∀ j, Commute (slice f j) ((-β) • Y))
    (hs : Charge.Ladder.smoothness (weights f ((-β) • Y)) (Fintype.card (Modes n r m)))
    (hk : Band n r m k) (hp : 0 < weights f ((-β) • Y) k) :
    Crest.Cheap (weights f ((-β) • Y)) k := by
  have hh (j) (ht : 0 < weights f ((-β) • Y) j) : State ((-β) • Y) (slice f j) :=
    ⟨hy.smul _,slice_proj _ _,hm _,ht⟩
  refine Crest.tight hp (fun _ => charge_support) hs ?_ ?_ ?_ ?_
  · rw [all_modes];linarith [hk.1,tiles_pos n r m]
  · rw [all_modes];linarith [hk.2,tiles_pos n r m]
  · intro j ht hw hj
    exact pair_down h (hh j ht) hw (hk.1.trans (by exact_mod_cast hj))
  intro j ht hw hj
  exact pair_up h (hh j ht) hw (le_trans (by exact_mod_cast hj) hk.2)

end Alcove
end Mol
end Plaquette
