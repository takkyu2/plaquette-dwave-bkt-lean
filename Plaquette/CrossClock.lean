module

public import Plaquette.ClockMirror
public import Plaquette.WeightedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Different time blocks give nonnegative quadratic forms even at overlapping sites. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable [Nonempty κ] {H X : Sq κ}

theorem loop_nonneg (h : H.IsSymm) (hx : Xᵀ = X) (β l r : ℝ) :
    0 ≤ loopTrace H β l r X X := by
  have ht := time_lower h hx (l+r) r
  rw [pair,add_sub_cancel_right] at ht
  rw [le_div_iff₀ (positive h _),zero_mul] at ht
  exact div_nonneg ht (positive h _).le

variable {I : Type} [Fintype I]

theorem mix_loop (h : H.IsSymm) (β l r : ℝ) (w : I → ℝ) (A : I → Sq κ)
    (ha : ∀ i, (A i)ᵀ = A i) :
    0 ≤ formOf (fun i j => loopTrace H β l r (A i) (A j)) w := by
  refine (loop_nonneg h (mix_tr w ha) β l r).trans_eq ?_
  simp only [mix,loopTrace,formOf,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Time

namespace Net
variable {I E : Type} [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time Surface
variable [Nonempty κ] {N : ℕ} {g β : ℝ}

omit [Nonempty κ] [Fintype I] [DecidableEq E] in
theorem reciprocal (i : I) : Reciprocal (G.channels i) := by
  intro s k
  rw [G.channels_stripe,G.channels_stripe,← (G.site i).tr,stripe_tr]
  cases G.odd i <;> rfl

omit [DecidableEq E] in
theorem unit_reverse (g : ℝ) (i : I) : (G.unitShot g i)ᵀ = G.unitShot g i := by
  rw [unitShot,smeared,transpose_smul,shot_tr (G.ham_sym g) (G.reciprocal i)]

omit [DecidableEq E] in
theorem separated_clocks (g β : ℝ) (u v : Fin N) (hu : u ≠ v) (w : I → ℝ) :
    0 ≤ formOf (G.reading g β u v) w := by
  have hh (a b : Fin N) (he : a < b) :
      0 ≤ formOf (G.reading g β a b) w := by
    have hp := mix_loop (G.ham_sym g) β (β-stampTime a b-80)
      (stampTime a b-80) w _ (G.unit_reverse g)
    simpa only [formOf,G.first_read g β he] using hp
  rcases lt_or_gt_of_ne hu with h|h
  · exact hh _ _ h
  · refine (hh _ _ h).trans_eq ?_
    rw [formOf,formOf,sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [reading,reading,later _ _ _ _ h,mul_comm (w _)]

theorem clock_price (hg : 0 ≤ g) (hb : 80*N ≤ β) (hN : 0 < N)
    (w : I → ℝ) (hw : mass w ≤ 2) :
    -(440000/(N:ℝ)) ≤ formOf (G.averaged g β N) w := by
  have he (u v : Fin N) :
      (if u = v then (-440000:ℝ) else 0) ≤ formOf (G.reading g β u v) w := by
    split
    · have ht := combine_uniform (A := G.reading g β u v) (B := 0)
        (fun i j => by simpa using G.reading_bound hg hb u v i j) w
      rw [show formOf (0 : I → I → ℝ) w = 0 by simp [formOf],sub_zero,abs_le] at ht
      linarith only [ht.1,pow_le_pow_left₀ (by unfold Time.mass; positivity) hw 2]
    · next hh => exact G.separated_clocks _ _ _ _ hh w
  have ht := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => he u v
  simp only [sum_ite_eq,ite_true,mem_univ,sum_const,card_univ,nsmul_eq_mul] at ht
  have hp : formOf (G.averaged g β N) w =
      (∑ u : Fin N, ∑ v : Fin N, formOf (G.reading g β u v) w) / (N:ℝ)^2 := by
    simp only [formOf,averaged,timeMean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
    rw [two_sums]
  rw [hp,le_div_iff₀ (by positivity)]
  refine le_trans ?_ ht
  rw [Fintype.card_fin]
  exact le_of_eq (by field_simp)

end Net
end Lattice
end Plaquette
