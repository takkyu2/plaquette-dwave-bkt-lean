module

public import Plaquette.LoamSolo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Local Lipschitz estimate for the full higher order term on a bounded patch. -/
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


def termPrice (K : ℕ) (M : ℝ) := 2*feePiece K M*(2*(2*M)^K)
def highPrice (K : ℕ) (M : ℝ) := 2^K*(2^K*termPrice K M)

variable [DecidableEq α]

omit [DecidableEq α] in
theorem sum_powers {a b : Finset α → Packet n} (he : 0 ≤ ε) (hm : 0 ≤ M)
    (hk : A.card ≤ K) (hv : ∀ U ⊆ A, Link s h t ε j X (a U) (b U) M) :
    Link s h t ε j X (∑ i ∈ A.powerset, a i) (∑ i ∈ A.powerset, b i) (2^K*M) := by
  refine (Link.sum fun i hi => hv i (mem_powerset.mp hi)).mono he ?_
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hm

theorem higher_link (hu : Stable (mid k L) u F) (hw : Stable (mid k L) w F)
    (he : 0 ≤ ε) (hm : 1 ≤ M) (hj : j ≤ k) (ha : A ⊆ E) (hF : E ⊆ F) (hk : E.card ≤ K)
    (hl : ∀ x ∈ E, Y' x ⊆ L x)
    (hp : ∀ x ∈ E, Link s h t ε j (Y' x) (p x) (q x) M)
    (hf : ∀ x ∈ E, Link s h t ε k (Y' x) (f x) (g x) M)
    (hc : ∀ x ∈ E, Dual ε (u x) (w x) M) :
    Link s h t ε k (region Y' A)
      (higher (mid k L) F u (survivors j k L p f) A)
      (higher (mid k L) F w (survivors j k L q g) A) (highPrice K M) := by
  have hh := (card_le_card ha).trans hk
  have hm' := zero_le_one.trans hm
  have he' : 0 ≤ termPrice K M := by unfold termPrice feePiece priceQ price; positivity
  unfold higher fuse highPrice
  refine sum_powers he (by positivity) hh fun U hU => sum_powers he he' hh fun V hV => ?_
  split
  · dsimp only
    split
    · have ht := survivor_link he hm hj (hU.trans ha) hl hp hf
      have hs := ((ht.larger (region_le Y' hU)).mono he (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 2*M) ((card_le_card hU).trans hh)) (by norm_num)))
      exact hs.scale (pieces hu hw hF hk he hm hc (hV.trans ha) _)
    exact (Link.zero ..).mono he he'
  exact (Link.zero ..).mono he he'

end Loam
end Coarse
end Plaquette
