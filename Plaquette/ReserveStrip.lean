module

public import Plaquette.ParityPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reserve half the local excitation energies at the endpoints of the marked edges. The cost is local even in a macroscopic system. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}

def reserve (r m : ℕ) (l : Local.Levels) (U d : ℝ) (X : Finset (Site n)) :=
  ∑ v ∈ X, paycell r m l U d v

theorem vertex_sum (A : Finset (Bond n)) (a : Site n → ℝ) (ha : ∀ v, 0 ≤ a v) :
    (∑ e ∈ A, (a e.1 + a (tip e))) ≤ 4 * ∑ v ∈ vertices A, a v := by
  have he (e : Bond n) (h : e ∈ A) :
      a e.1 + a (tip e) = ∑ v ∈ vertices A, if e ∈ starAt v then a v else 0 := by
    have hf : (vertices A).filter (fun v => e ∈ starAt v) = {e.1,tip e} := by
      ext v
      rw [mem_filter,star_iff,mem_insert,mem_singleton]
      have := left h
      have := right h
      grind
    rw [← sum_filter,hf,sum_insert (by simp [Ne.symm (tip_ne e)]),sum_singleton]
  rw [sum_congr rfl he,sum_comm,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ha v)
  have hh : A.filter (fun e => e ∈ starAt v) ⊆ starAt v := fun _ h => (mem_filter.mp h).2
  exact_mod_cast (card_le_card hh).trans (stars_card _)

theorem reserve_covers (h : Local.Matches l U d) (A : Finset (Bond n))
    (x : Labels n r m → ℝ) :
    (Local.gap/8) * (∑ e ∈ A, pairCost pbit x e) ≤
      x ⬝ᵥ (reserve r m l U d (vertices A) *ᵥ x) := by
  rw [reserve,sum_mulVec,dotProduct_sum]
  refine le_trans ?_ (sum_le_sum fun v _ => cell_dominates h v x)
  rw [← Finset.mul_sum]
  have hv := vertex_sum A (fun v => x ⬝ᵥ (oddAt pbit v *ᵥ x))
    (fun _ => (event_proj _).nonneg _)
  exact (mul_le_mul_of_nonneg_left hv (by norm_num [Local.gap] : 0 ≤ Local.gap/8)).trans_eq
    (by ring)

theorem reserve_sym (l : Local.Levels) (U d : ℝ) (r m : ℕ) (X : Finset (Site n)) :
    (reserve r m l U d X).IsSymm := by
  refine symm_sum _ _ fun v => symm_sum _ _ fun z => ?_
  have hs : (Local.base l U d).IsSymm := Local.sym l U d
  rw [seat,retain,Local.ambient,AlgHom.comp_apply]
  exact (op_symm _ (Wedge.symm _ hs)).smul _

theorem seat_away {v u : Site n} {z w : Face r m} (h : (u,w) ≠ (v,z))
    (l : Local.Levels) (U d : ℝ) (A : Op Local.Orb) :
    Commute (seat l U d u w) (Local.ambient (place v z) (doubled n r m) A) := by
  have ht := far_atom h U d (Local.mu l.X l.Y) A
  refine Commute.smul_left ?_ _
  unfold Local.ambient
  rw [AlgHom.comp_apply,AlgHom.comp_apply]
  apply Commute.map
  rw [Local.base,Local.shifted,map_sub,map_smul,map_one]
  exact ht.sub_left ((Commute.one_left _).smul_left _)

end Odd
end Plaquette
