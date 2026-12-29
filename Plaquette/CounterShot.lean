module

public import Plaquette.HeatBand
public import Plaquette.CrossClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Centering in a finite system. The backwards heat factors are always evaluated in closed traces. -/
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

def centered (g : ℝ) (i : I) :=
  bracketed (G.ham g) (-40) (G.unitShot g i)

omit [DecidableEq E] in
theorem centered_tr (g : ℝ) (i : I) : (G.centered g i)ᵀ = G.centered g i := by
  rw [centered,bracketed,transpose_mul,transpose_mul,heat_tr,(G.ham_sym g).eq,
    G.unit_reverse g,Matrix.mul_assoc]

omit [Nonempty κ] [DecidableEq E] in
theorem center_pair (g β t : ℝ) (i j : I) :
    Time.pair (G.ham g) β t (G.centered g i) (G.centered g j) =
      loopTrace (G.ham g) β (β-t-80) (t-80) (G.unitShot g i) (G.unitShot g j) := by
  change loopTrace _ _ _ _ _ _ = _
  rw [centered,centered,shift_loop,show (2:ℝ)*(-40) = -80 by norm_num]
  rfl

omit [DecidableEq E] in
theorem mixed_read (g β : ℝ) (u v : Fin N) (hu : u ≠ v) (w : I → ℝ) :
    Time.pair (G.ham g) β (lag u v) (mix w (G.centered g)) (mix w (G.centered g)) =
      formOf (G.reading g β u v) w := by
  rw [mix_pair]
  have he {i j : Fin N} (h : i < j) (p q : I) :
      Time.pair (G.ham g) β (lag i j) (G.centered g p) (G.centered g q) =
        G.reading g β i j p q := by
    rw [G.center_pair,lag_order h,G.first_read g β h]
  rcases lt_or_gt_of_ne hu with h|h
  · simp only [formOf,he h]
  rw [formOf,formOf,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [lag_swap,he h,mul_comm (w j),reading,reading,later _ _ _ _ h]

theorem full_move (hg : 0 ≤ g) (hi : g ≤ 1/10^18) (ht : 4176 ≤ t) (hb : t+4176 ≤ β)
    (w : I → ℝ) (hw : mass w ≤ 2) :
    |Time.pair (G.ham g) β t (mix w (G.centered g)) (mix w (G.centered g)) -
      Time.pair (G.ham g) β t (mix w G.east) (mix w G.east)| ≤ 2/10^8 := by
  rw [mix_pair,mix_pair]
  simp only [G.center_pair]
  exact (combine_uniform (G.pair_move hg hi ht hb) w).trans
    (by linarith only [pow_le_pow_left₀ (by unfold Time.mass; positivity) hw 2])

end Net
end Lattice
end Plaquette
