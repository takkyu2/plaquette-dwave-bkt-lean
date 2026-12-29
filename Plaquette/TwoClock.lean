module

public import Plaquette.ClockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Comparison at the two-point level, valid for coincident squares as well. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time
variable [Nonempty κ] {g t : ℝ}


open Surface
variable {β : ℝ} {N : ℕ}

theorem reading_point (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (hb : 80*N+4176 ≤ β)
    (u v : Fin N) (i j : I) :
    |G.reading g β u v i j -
      Time.pair (G.ham g) β (lag u v) (G.east i) (G.east j)| ≤ penalty u v := by
  have hf (a b : Fin N) (i j : I) (ht : 4176 ≤ lag a b) (hl : a < b) :
      |G.reading g β a b i j -
        Time.pair (G.ham g) β (lag a b) (G.east i) (G.east j)| ≤ 4/10^9 := by
    rw [G.first_read g β hl,← lag_order hl]
    exact G.pair_move hg hε ht (by linarith [lag_lt a b]) i j
  rw [penalty]
  split
  · have hr := G.reading_bound hg (by linarith : 80*N ≤ β) u v i j
    have hp : |Time.pair (G.ham g) β (lag u v) (G.east i) (G.east j)| ≤ 1/2*(1/2) :=
      pair_bound (G.ham_sym g) (lag_pos _ _) (by linarith [lag_lt u v])
        ((G.site i).x_norm _) ((G.site j).x_norm _)
    exact (abs_sub _ _).trans ((add_le_add hr hp).trans (by norm_num))
  next h =>
    rw [add_zero]
    rcases lt_trichotomy u v with he|he|he
    · exact hf u v i j (le_of_not_gt h) he
    · subst v; norm_num [lag_zero] at h
    · rw [reading,later _ _ v u he,
        pair_symm (G.ham_sym g) (show (G.east i)ᵀ = G.east i from (G.site i).x_tr _)
          (show (G.east j)ᵀ = G.east j from (G.site j).x_tr _),lag_swap]
      exact hf v u j i (by rw [lag_swap]; exact le_of_not_gt h) he

end Net

open Surface Time
variable {N : ℕ}

def timeMean (N : ℕ) (F : Fin N → Fin N → ℝ) :=
  (∑ u, ∑ v, F u v) / (N:ℝ)^2

theorem mean_price (hN : 10^20 ≤ N) (F G : Fin N → Fin N → ℝ)
    (h : ∀ i j, |F i j - G i j| ≤ penalty i j) :
    |timeMean N F - timeMean N G| ≤ 5/10^9 := by
  rw [timeMean,timeMean,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),
    div_le_iff₀ (by have : 0 < N := (by omega); positivity)]
  simp only [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (sum_le_sum (g := fun _ => (N:ℝ)*(5/10^9)) (fun i _ => ?_)) ?_
  · exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j)).trans
      (penalty_row hN i)
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; exact le_of_eq (by ring)

def timePair {κ : Type} [Fintype κ] [DecidableEq κ] (H : Sq κ) (β : ℝ) (N : ℕ)
    (X Y : Sq κ) := timeMean N fun u v => Time.pair H β (lag u v) X Y


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


variable [Nonempty κ] {N : ℕ} {g β : ℝ}

def averaged (g β : ℝ) (N : ℕ) (i j : I) :=
  timeMean N fun u v => G.reading g β u v i j

theorem averaged_error (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (hN : 10^20 ≤ N)
    (hb : 80*N+4176 ≤ β) (i j : I) :
    |G.averaged g β N i j - timePair (G.ham g) β N (G.east i) (G.east j)| ≤ 5/10^9 :=
  mean_price hN _ _ (fun u v => G.reading_point hg hε hb u v i j)


end Net
end Lattice
end Plaquette
