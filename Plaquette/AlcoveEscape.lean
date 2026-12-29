module

public import Plaquette.AlcoveEmbed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! The canonical excited-state weight near a peak of the tilted population. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

variable [Nonempty τ] (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

def weights (f : Amplify (Fock ι) τ) (K : Sq τ) (j : ℤ) := mass K (slice f j)

theorem escape (h : Matches l U d) {H W : Sq τ}
    (hs : State ((-β) • H) (slice f j))
    (hk : Crest.Cheap (weights f ((-β) • H)) j) (hβ : 0 ≤ β)
    (hw : Bound W r) (hr : 0 ≤ r)
    (hc : ∀ A, Commute (H - ambient v f (base l U d) - W) (ambient v f A)) :
    β * gap * mean ((-β) • H) (slice f j) (ambient v f (high l)) ≤
      16 * β * r^2 / gap + 1024 * Real.exp (200 - β * gap / 2) := by
  have ha : ∑ i, (ambient v f (drop l i))ᵀ * ambient v f (drop l i) =
      ambient v f (high l) := by
    simp only [← ambient_adj,← map_mul,← map_sum,drop_all]
  have hcount : Fintype.card (Fock Orb) = 256 := by simp [Fock,Orb]
  have hm (i : Fock Orb) : ∃ Q, Projection Q ∧ ambient v f (drop l i) * slice f j =
      Q * ambient v f (drop l i) ∧ mass ((-β) • H) Q ≤ Real.exp 200 * mass ((-β) • H) (slice f j) := by
    refine ⟨_,slice_proj f _,drop_move v f l i j,hk _ ?_⟩
    have hi : i.card ≤ 8 := by simpa [Orb] using (card_le_univ i)
    have hi' : (i.card:ℝ) ≤ 8 := by exact_mod_cast hi
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith [(Nat.cast_nonneg (α:=ℝ) i.card)]⟩
  have he := leakage hs hm hβ (ambient_high v f l) ha
    (fun i => by rw [← map_mul,h.drop_zero,map_zero])
    (fun i => hc _) (by rw [← map_mul,h.high_base]) hw hr
    (by norm_num [gap] : 0 < gap) (f.compare (Wedge.compare v (high_gap h)))
  rw [hcount] at he
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*256 = 1024 by norm_num] at he
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc 1024]
  exact he


end Alcove
end Plaquette
