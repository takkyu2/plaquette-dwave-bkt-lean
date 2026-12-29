module

public import Plaquette.LoamHigher
public import Plaquette.LoamVoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A finite support cutoff for exact comparisons at one step. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {α : Type} {A B E : Finset α} {H : Contact α} {w u : α → ℂ} {K : ℕ}

variable {L Y' : α → Label n} {p q f g : α → Packet n} {F : Finset α}


theorem Link.trim (he : 0 ≤ ε) (hm : 0 ≤ M) (hk : E.card ≤ K) (A : Finset α)
    (hp : ∀ x ∈ A, x ∉ E → p x = 0) (hq : ∀ x ∈ A, x ∉ E → q x = 0)
    (hv : ∀ x ∈ A, x ∈ E → Link s h t ε j X (p x) (q x) M) :
    Link s h t ε j X (∑ i ∈ A, p i) (∑ i ∈ A, q i) (K*M) := by
  let U := A.filter (· ∈ E)
  have hl : U ⊆ A := filter_subset ..
  have hr : U ⊆ E := fun i hi => (mem_filter.mp hi).2
  rw [← sum_subset hl (f:=p) (fun i hi he => hp i hi fun hz => he (mem_filter.mpr ⟨hi,hz⟩)),
    ← sum_subset hl (f:=q) (fun i hi he => hq i hi fun hz => he (mem_filter.mpr ⟨hi,hz⟩))]
  exact (Link.sum fun i hi => hv i (hl hi) (hr hi)).mono he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hr).trans hk) hm)

def zeroAway (F E : Finset α) (Y' : α → Label n) (X : Label n) (p f : α → Packet n)
    (u : α → ℂ) :=
  ∀ x ∈ F, Y' x ⊆ X → x ∉ E → p x = 0 ∧ f x = 0 ∧ u x = 0

variable [DecidableEq α]

theorem empty_zone (hz : zeroAway F E Y' X p f u)
    (ha : A ∈ (zones (graph (reach k) Y') F).filter (fun A => region Y' A = X))
    (hn : A ∉ E.powerset) (j : ℕ) (L : α → Label n) :
    higher (mid k L) F u (survivors j k L p f) A = 0 := by
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨i,hi,hv⟩ := not_subset.mp (mt mem_powerset.mpr hn)
  obtain ⟨hp,hf,hw⟩ := hz i ((mem_zones.mp ha).1 hi)
    (fun y hy => hx ▸ mem_region.mpr ⟨i,hi,hy⟩) hv
  exact no_high hi hp hf hw j k L F

theorem tail_link (hu : Stable (mid k L) u F) (hw : Stable (mid k L) w F)
    (he : 0 ≤ ε) (hm : 1 ≤ M) (hj : j ≤ k) (hF : E ⊆ F) (hk : E.card ≤ K)
    (hl : ∀ x ∈ E, Y' x ⊆ L x)
    (hp : ∀ x ∈ E, Link s h t ε j (Y' x) (p x) (q x) M)
    (hf : ∀ x ∈ E, Link s h t ε k (Y' x) (f x) (g x) M)
    (hc : ∀ x ∈ E, Dual ε (u x) (w x) M)
    (hz : zeroAway F E Y' X p f u) (hz' : zeroAway F E Y' X q g w) :
    Link s h t ε k X (errorGas j k F L Y' p f u X) (errorGas j k F L Y' q g w X)
      ((2:ℝ)^K * highPrice K M) := by
  have ho := zero_le_one.trans hm
  have hn : 0 ≤ highPrice K M := by unfold highPrice termPrice feePiece priceQ price; positivity
  have hb : E.powerset.card ≤ 2^K := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hk
  unfold errorGas nonlinear packUp press
  rw [show (2:ℝ)^K = ((2^K:ℕ):ℝ) by norm_num]
  refine Link.trim he hn hb _ (fun _ ha hm => empty_zone hz ha hm j L)
    (fun _ ha hm => empty_zone hz' ha hm j L) ?_
  intro A ha hm
  rw [← (mem_filter.mp ha).2]
  exact higher_link hu hw he (by assumption) hj (mem_powerset.mp hm) hF hk hl hp hf hc

end Loam
end Coarse
end Plaquette
