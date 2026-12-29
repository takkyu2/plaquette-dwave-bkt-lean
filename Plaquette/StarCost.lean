module

public import Plaquette.StarField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Combine all six directions and the complete graph at each cell. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (G : Net κ (Piece n d 64) (Strut n d 64)) {g β : ℝ}

def heightSum (g β : ℝ) (x : Grid n d) := ∑ i, G.avg g β (G.up (x,i))


theorem inner_price (hn : n ≤ 3)
    (hl : ∀ x k, G.left (inRod x k) = (x,k.val.1))
    (hr : ∀ x k, G.right (inRod x k) = (x,k.val.2))
    (hp : ∀ x k, G.p (inRod x k) = G.q (inRod x k))
    (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (x : Grid n d) :
    (∑ k : Pair 64, score G g β (inRod x k)) - 2*n*pole * heightSum G g β x ≤
      4096*jj * blockEnergy G g β x - 504*jj + 1315 := by
  have he (k : Pair 64) := G.inside_link hc hg hi (inRod x k) (hp x k)
  simp only [hl,hr] at he
  refine (sub_le_sub (sum_le_sum fun i _ => he i) le_rfl).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    pair_size]
  have hu : |2*(n:ℝ)| ≤ 6 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [show (n:ℝ) ≤ 3 by exact_mod_cast hn]
  have ht := G.bundle_field (G.law g β) hu (atCell 64 x)
  unfold blockEnergy atCell heightSum at *
  push_cast
  linarith only [ht]

theorem outer_price (hd : 0 < d)
    (hl : ∀ a x i, G.left (outRod a x i) = (x,i))
    (hr : ∀ a x i, G.right (outRod a x i) = (step a x,i))
    (he : ∀ a x i, G.p (outRod a x i) ≠ G.q (outRod a x i))
    (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) :
    (∑ a, ∑ x, ∑ i, score G g β (outRod a x i)) +
      2*n*pole * (∑ x, heightSum G g β x) ≤ (1320 + 1008.64*n) * volume n d := by
  have hh (a : Fin n) (x : Grid n d) (i : Fin 64) :
      score G g β (outRod a x i) ≤ 15.76 + prize * bonds G (G.avg g β) x (step a x) i -
        pole * (G.avg g β (G.up (x,i)) + G.avg g β (G.up (step a x,i))) := by
    have hv := G.outer_link (G.law g β) hc hg hi _ (he a x i)
    simp only [Net.l,Net.r,hl,hr] at hv
    exact hv
  have ht := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun i _ => hh a x i
  have hz (a : Fin n) :
      (∑ x, ∑ i, G.avg g β (G.up (step a x,i))) = ∑ x, heightSum G g β x :=
    sum_forward a (heightSum G g β)
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hz,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat] at ht
  have hw := mul_le_mul_of_nonneg_left (stars_price G (G.law g β) hd) prize_nonneg
  have hv := volume_pos n d
  unfold heightSum volume at *
  linarith only [ht,hw,
    mul_le_mul_of_nonneg_right prize_le hv.le]

end Crystal
end Plaquette
