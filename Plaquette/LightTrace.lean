module

public import Plaquette.LightPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite spectral trace estimates for a bipartite grid in terms of its even walk counts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

variable {V : Type} [Fintype V] (f : V → ℝ)
  (hb : ∀ k, |f k| ≤ 1) (hs : ∀ p : ℝ → ℝ, ∑ k, p (-f k) = ∑ k, p (f k))

include hs in
theorem price_sum (m : ℕ) :
    ∑ k, price (m+1) (f k) =
      ∑ k, price m (f k) + toll m * ∑ k, f k ^ (2*(m+1)) := by
  have he := sum_congr (rfl : (univ : Finset V) = univ) (fun k _ => price_pair m (f k))
  simp only [sum_add_distrib,hs,← mul_sum] at he
  linarith only [he]

include hs in
theorem price_total (m : ℕ) :
    ∑ k, price m (f k) =
      Fintype.card V * (1/2:ℝ) + ∑ i ∈ range m, toll i * ∑ k, f k ^ (2*(i+1)) := by
  induction m with
  | zero => simp [price_zero,nsmul_eq_mul]
  | succ m h => rw [price_sum f hs,h,sum_range_succ,add_assoc]

include hb hs
theorem minus_total (he : (Fintype.card V:ℝ)/6 ≤ ∑ k, f k^2) :
    ∑ k, minus (f k) ≤ 0.450*Fintype.card V := by
  have hh := sum_le_sum (s:=univ) fun k _ => cap_minus (hb k)
  simp only [sum_add_distrib,sum_sub_distrib,hs,div_eq_mul_inv,← sum_mul,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul] at hh
  linarith only [hh,he,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

theorem plus_total {m : ℕ}
    (hm : ∀ j, j ≤ m → ∑ k, f k^(2*j) ≤ Fintype.card V * u j^2)
    (hc : 4*u (2*m) * ∑ k, heat (f k) ≤ 0.003*Fintype.card V) :
    ∑ k, plus (f k) ≤ 1.212*Fintype.card V := by
  have hh := sum_le_sum (s:=univ) fun k _ => cap_plus m (hb k)
  rw [sum_add_distrib,← mul_sum,price_total f hs] at hh
  refine hh.trans ?_
  have ht : ∑ i ∈ range m, toll i * ∑ k, f k^(2*(i+1)) ≤
      Fintype.card V * ∑ i ∈ range m, toll i * u (i+1)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left
      (hm (i+1) (mem_range.mp hi)) (toll_pos i).le).trans_eq (by ring)
  linarith only [ht,hc,mul_le_mul_of_nonneg_left (walk_price m)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]


end Light
end Crystal
end Plaquette
