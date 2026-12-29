module

public import Plaquette.LoamInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A uniform Lipschitz bound for every scalar exclusion coefficient on at most K labels. -/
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


def priceQ (K : ℕ) (M : ℝ) :=
  2*price K M * (Real.exp K + Real.exp K * price K M * Real.exp K)

def feePiece (K : ℕ) (M : ℝ) := 2^K * (2*1*priceQ K M)

variable [DecidableEq α] {F : Finset α}

theorem quotient (hu : Stable H u F) (hw : Stable H w F) (hf : E ⊆ F)
    (hk : E.card ≤ K) (he : 0 ≤ ε) (hm : 1 ≤ M) (hc : ∀ x ∈ E, Dual ε (u x) (w x) M)
    (ha : A ⊆ E) (B : Finset α) :
    Dual ε (quotGas H u B A) (quotGas H w B A) (priceQ K M) := by
  have hl : Real.exp (A.card:ℝ) ≤ Real.exp K := Real.exp_le_exp.mpr
    (by exact_mod_cast (card_le_card ha).trans hk)
  obtain ⟨hu₁,hu₂⟩ := hu A (ha.trans hf)
  obtain ⟨hw₁,hw₂⟩ := hw A (ha.trans hf)
  unfold quotGas
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (gas_control (sdiff_subset.trans ha) hk he hm hc H).mul
    ((gas_control ha hk he hm hc H).inverse he hu₁ hw₁ (hu₂.trans hl) (hw₂.trans hl))

theorem pieces (hu : Stable H u F) (hw : Stable H w F) (hf : E ⊆ F)
    (hk : E.card ≤ K) (he : 0 ≤ ε) (hm : 1 ≤ M) (hc : ∀ x ∈ E, Dual ε (u x) (w x) M)
    (ha : A ⊆ E) (B : Finset α) :
    Dual ε (piece H u B A) (piece H w B A) (feePiece K M) := by
  unfold piece mob
  refine (Dual.sum (M:=2*1*priceQ K M) ?_).mono he ?_
  · intro V hv
    exact (Dual.same he (by simp)).mul (quotient hu hw hf hk he hm hc
      ((mem_powerset.mp hv).trans ha) B)
  unfold feePiece
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ((card_le_card ha).trans hk))
  have hp := zero_le_one.trans hm
  unfold priceQ price
  positivity

end Loam
end Coarse
end Plaquette
