module

public import Plaquette.CounterShot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The contribution from coincident clock labels is bounded uniformly before spatial averaging. -/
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


open Band Surface
variable {N : ℕ} {β : ℝ}

def take (g β : ℝ) (N : ℕ) (w : I → ℝ) :=
  80*N * formOf (G.averaged g β N) w + 8800000 * Time.mass w ^ 2

theorem charge_row (hg : 0 ≤ g) (hb : 80*((N:ℝ)+1) ≤ β) (w : I → ℝ)
    (u : Fin (N+1)) :
    row (G.ham g) β (mix w (G.centered g)) u ≤
      80 * (∑ v, formOf (G.reading g β u v) w) + 8800000 * Time.mass w ^ 2 := by
  let F := fun t => Time.pair (G.ham g) β t (mix w (G.centered g)) (mix w (G.centered g))
  have he (v : Fin (N+1)) : skip F u v ≤
      formOf (G.reading g β u v) w + if u = v then 110000 * Time.mass w ^ 2 else 0 := by
    rw [skip]
    split
    · have ht := combine_uniform (A := G.reading g β u v) (B := 0)
        (fun i j => by simpa using G.reading_bound hg (by push_cast; exact hb) u v i j) w
      rw [show formOf (0 : I → I → ℝ) w = 0 by simp [formOf],sub_zero,abs_le] at ht
      linarith only [ht.1]
    · next hh => exact le_of_eq ((G.mixed_read g β u v hh w).trans (add_zero _).symm)
  have ht := sum_le_sum (s := univ) fun v _ => he v
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ht
  unfold Band.row
  change 80 * (∑ v, skip F u v) ≤ _
  linarith only [ht]

theorem cheap_row (hg : 0 ≤ g) (hb : 80*((N:ℝ)+1) ≤ β)
    (w : I → ℝ) :
    ∃ u : Fin (N+1), row (G.ham g) β (mix w (G.centered g)) u ≤ G.take g β (N+1) w := by
  have hp : formOf (G.averaged g β (N+1)) w =
      (∑ u : Fin (N+1), ∑ v, formOf (G.reading g β u v) w) / ((N:ℝ)+1)^2 := by
    simp only [formOf,averaged,timeMean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div,
      Nat.cast_add,Nat.cast_one]
    rw [two_sums]
  by_contra! h
  have he := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (N+1))) fun u _ =>
    (h u).trans_le (G.charge_row hg hb w u)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,Fintype.card_fin,take,hp] at he
  push_cast at he
  field_simp at he
  linarith only [he]

end Net
end Lattice
end Plaquette
