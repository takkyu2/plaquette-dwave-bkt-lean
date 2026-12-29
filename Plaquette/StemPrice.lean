module

public import Plaquette.StemLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only traversed edges can lose their small activity factor. Charge the loss to their marks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

def Pin (a b : ℝ) (F : Errors n) :=
  ∀ (A : Part n) (u : Current n),
    ‖(Cable.coat a F A u:ℂ)‖ ≤ (6*Cable.reserve b)^A.card * Fog.decay A u

def basePrice (b : ℝ) := 1 + Real.exp (50*b^2)/(6*Cable.reserve b)

theorem price_one (hb : Big b) : 1 ≤ basePrice b := by
  have := Cable.reserve_pos hb
  unfold basePrice
  exact le_add_of_nonneg_right (by positivity)

theorem base_price (ha : Big a) (hab : a ≤ b) (A : Part n) (u : Current n) :
    ‖∏ e ∈ A, edgeBase a u e‖ ≤
      (basePrice b * (6*Cable.reserve b))^A.card * Fog.decay A u := by
  have hr := Cable.reserve_pos (ha.trans hab)
  have hl : Real.exp (50*b^2) ≤ basePrice b * (6*Cable.reserve b) := by
    rw [basePrice,add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  simp only [edgeBase,← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs]
  exact Fog.base_cap ha hab hl _ _

theorem marked_one (ha : Big a) (hab : a ≤ b) (hf : Pin a b F) (u : Current n)
    (hb : B ⊆ A) (hB : A \ B ⊆ S) :
    ‖(Cable.coat a F B u:ℂ) * ∏ e ∈ A \ B, edgeBase a u e‖ ≤
      (basePrice b)^S.card * ((6*Cable.reserve b)^A.card * Fog.decay A u) := by
  have hr := Cable.reserve_pos (ha.trans hab)
  rw [norm_mul,mul_comm]
  refine (mul_le_mul (base_price ha hab _ _) (hf _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (base_price ha hab (A \ B) u))).trans ?_
  rw [mul_mul_mul_comm,mul_pow,mul_assoc (basePrice b ^ _),← pow_add,card_sdiff_add_card_eq_card hb,
    mul_assoc (basePrice b ^ _),Fog.decay,Fog.decay,Fog.decay,prod_sdiff hb]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (price_one (ha.trans hab))
    (card_le_card hB)) (mul_nonneg (by positivity) (Fog.decay_pos ..).le)

theorem marked_bound (ha : Big a) (hab : a ≤ b) (hf : Pin a b F)
    (hs : S ⊆ A) (u : Current n) :
    ‖marked a F A u S‖ ≤
      (2*basePrice b)^S.card * ((6*Cable.reserve b)^A.card * Fog.decay A u) := by
  rw [marked_eq _ _ _ hs]
  refine (norm_sum_le ..).trans ((sum_le_sum fun T hT => marked_one ha hab hf u
    (union_subset sdiff_subset ((mem_powerset.mp hT).trans hs)) (S:=S) ?_).trans_eq ?_)
  · intro e he
    obtain ⟨hh,hn⟩ := mem_sdiff.mp he
    by_contra h
    exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hh,h⟩))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow 2 (basePrice b),mul_assoc]

end Stem
end Plaquette
