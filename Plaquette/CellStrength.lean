module

public import Plaquette.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum the two different energy estimates, with separate constants
for inRod and outRod struts. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


abbrev atCell (M : ℕ) (x : Grid n d) (i : Fin M) : Piece n d M := (x,i)
abbrev bulk (n d : ℕ) := Fock (Full n d 64)
abbrev CrystalNet (n d : ℕ) := Net (bulk n d) (Piece n d 64) (Strut n d 64)
abbrev inRod (x : Grid n d) (k : Pair M) : Strut n d M := .inl (x,k)
abbrev outRod (a : Fin n) (x : Grid n d) (i : Fin M) : Strut n d M := .inr (a,x,i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable (G : Net κ (Piece n d 64) (Strut n d 64)) (g β : ℝ)

def score (e : Strut n d 64) := G.avg g β (G.W e) - G.trialGain e

def blockEnergy (x : Grid n d) :=
  G.avg g β (G.spinMean (atCell 64 x) * G.spinMean (atCell 64 x))

variable {g β}

theorem within (hl : ∀ x k, G.left (inRod x k) = (x,k.val.1))
    (hr : ∀ x k, G.right (inRod x k) = (x,k.val.2))
    (hp : ∀ x k, G.p (inRod x k) = G.q (inRod x k))
    (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (x : Grid n d) :
    (∑ k : Pair 64, score G g β (inRod x k)) ≤
      4096*jj * blockEnergy G g β x - 504*jj + 207 := by
  have he (k : Pair 64) := G.inside_link hc hg hi (inRod x k) (hp x k)
  simp only [hl,hr] at he
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    pair_size]
  have ht := G.bundle (G.law g β) (atCell 64 x)
  unfold blockEnergy atCell at *
  push_cast
  linarith only [ht]

theorem score_cap (hn : n ≤ 3)
    (hl : ∀ x k, G.left (inRod x k) = (x,k.val.1))
    (hr : ∀ x k, G.right (inRod x k) = (x,k.val.2))
    (hp : ∀ x k, G.p (inRod x k) = G.q (inRod x k))
    (he : ∀ a x i, G.p (outRod a x i) ≠ G.q (outRod a x i))
    (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) :
    G.avg g β G.gain - (∑ e, G.trialGain e) ≤
      4096*jj * (∑ x, blockEnergy G g β x) +
      (14175 - 504*jj)*Fintype.card (Grid n d) := by
  rw [Net.gain,map_sum,← sum_sub_distrib]
  change (∑ e, score G g β e) ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hou (a : Fin n × Grid n d × Fin 64) : score G g β (.inr a) ≤ 72.75 :=
    G.crossing_link (G.law g β) _ (he a.1 a.2.1 a.2.2)
  refine (add_le_add (sum_le_sum fun x _ => within G hl hr hp hc hg hi x)
    (sum_le_sum fun a _ => hou a)).trans ?_
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin]
  push_cast
  have hh : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (Fintype.card (Grid n d):ℝ))]

end Crystal
end Plaquette
