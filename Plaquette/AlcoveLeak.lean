module

public import Plaquette.AlcovePass
public import Plaquette.AlcoveTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Uniform leakage with bounded ratios of charge sectors reached by the local drops. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

variable [Nonempty ι] {A : α → Sq ι} {u : ℝ}

theorem drop_sum (hs : State ((-β) • H) P)
    (hm : ∀ i, ∃ Q, Projection Q ∧ A i * P = Q * A i ∧ mass ((-β) • H) Q ≤ u * mass ((-β) • H) P)
    (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (t : ℝ) :
    let ω := mean ((-β) • H) P
    β * (ω D + ω (R * W) - r * ω R) - t * ω R ≤
      Fintype.card α * u * Real.exp (-t) := by
  let ω := mean ((-β) • H) P
  have hl (i : α) :
      β * (ω ((A i)ᵀ * A i * D) + ω ((A i)ᵀ * A i * W) -
        r * ω ((A i)ᵀ * A i)) - t * ω ((A i)ᵀ * A i) ≤ Real.exp (-t) * u := by
    obtain ⟨Q,hq,heq,hq'⟩ := hm i
    have he := passive hs hq heq (Gibbs.dual_le_one hR hA i) hq' t
    rw [Gibbs.drop_identity H D W _ β t (ha i) (hc i),map_sub,map_smul,map_smul,map_sub,map_add,
      smul_eq_mul,smul_eq_mul] at he
    have hu := upper hs hw (A i)
    refine le_trans ?_ he
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hu) hβ) le_rfl
  have ht := sum_le_sum (s := univ) fun i _ => hl i
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,← map_sum,
    ← Finset.sum_mul,hA,hd,sum_const,card_univ,nsmul_eq_mul] at ht
  exact ht.trans_eq (by ring)

theorem leakage (hs : State ((-β) • H) P)
    (hm : ∀ i, ∃ Q, Projection Q ∧ A i * P = Q * A i ∧ mass ((-β) • H) Q ≤ u * mass ((-β) • H) P)
    (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hg : ∀ x : ι → ℝ, δ * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x)) :
    β * δ * mean ((-β) • H) P R ≤
      16 * β * r^2 / δ + 4 * Fintype.card α * u * Real.exp (-(β * δ / 2)) := by
  let ω := mean ((-β) • H) P
  have h₀ : δ * ω R ≤ ω D := by
    rw [← smul_eq_mul δ,← map_smul]
    exact mono hs fun x => by simpa [smul_mulVec,dotProduct_smul] using hg x
  have ht := drop_sum hs hm hβ hR hA ha hc hd hw (β * δ / 2)
  have hf := (abs_le.mp (proj_cross hs hR hw hr)).1
  obtain ⟨hp,hq,_⟩ := root_bound hs hR
  have hu := Gibbs.absorb hδ r hp
  have he : δ * ω R - (δ / 4 * ω R + 4 * r^2 / δ) ≤
      ω D + ω (R * W) - r * ω R := by
    linarith [mul_le_mul_of_nonneg_left hq hr]
  have hi := mul_le_mul_of_nonneg_left he hβ
  dsimp only at ht
  simp only [div_eq_mul_inv _ δ] at hi ⊢
  linarith only [ht,hi]


end Alcove
end Plaquette
