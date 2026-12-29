module

public import Plaquette.CounterShot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One centered insertion paired with an arbitrary bounded observable. -/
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


open Band
variable {β : ℝ}

omit [Nonempty κ] [Fintype I] [DecidableEq E] in
theorem reclose (H B X : Sq κ) (β t : ℝ) :
    Time.pair H β t (bracketed H (-40) B) X =
      loopTrace H β (β-t-4176) (t-4176) (bracketed H 2048 B) (bracketed H 2088 X) := by
  have he : bracketed H 2088 (bracketed H (-40) B) = bracketed H 2048 B := by
    rw [bracketed,bracketed,bracketed,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← heat_add,Matrix.mul_assoc,← heat_add]
    norm_num
  rw [← he,shift_loop,show β-t-4176+2*2088 = β-t by ring,show t-4176+2*2088 = t by ring]
  rfl

theorem drift (hg : 0 ≤ g) (hi : g ≤ 1/10^18) (ht : 4176 ≤ t) (hb : t+4176 ≤ β)
    (i : I) {X : Sq κ} (hX : ‖X‖ ≤ 2) :
    |Time.pair (G.ham g) β t (G.centered g i) X -
      Time.pair (G.ham g) β t (G.east i) X| ≤ 2/10^9 := by
  have hx := (Estimate.insert (G.ham g) hX).bracket (by norm_num : (0:ℝ) ≤ 2088)
  rw [show (2088:ℝ)+0+2088 = 4176 by norm_num] at hx
  have he := loop_bound (β := β) (G.ham_sym g) (show 0 ≤ β-t-4176 by linarith only [hb])
    (show 0 ≤ t-4176 by linarith only [ht]) (by ring) (G.shot_move hg hi i) hx
  have hh : G.sand g (G.snapshot g i) = bracketed (G.ham g) 2088 (G.east i) := by
    unfold sand snapshot bracketed
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,Matrix.mul_assoc,← heat_add]
    norm_num
  rw [hh] at he
  have hs (H U V W : Sq κ) (l r : ℝ) : loopTrace H β l r (U-V) W =
      loopTrace H β l r U W - loopTrace H β l r V W := by
    simp only [loopTrace,mul_sub,sub_mul,trace_sub,sub_div]
  rw [hs,shift_loop,show β-t-4176+2*2088 = β-t by ring,show t-4176+2*2088 = t by ring] at he
  rw [centered,reclose]
  exact he.trans (by norm_num)

theorem drift_sum (hg : 0 ≤ g) (hi : g ≤ 1/10^18) (ht : 4176 ≤ t) (hb : t+4176 ≤ β)
    {w : I → ℝ} (hw : mass w ≤ 2) {X : Sq κ} (hX : ‖X‖ ≤ 2) :
    |Time.pair (G.ham g) β t (mix w (G.centered g)) X -
      Time.pair (G.ham g) β t (mix w G.east) X| ≤ 4/10^9 := by
  have he (A : I → Sq κ) :
      Time.pair (G.ham g) β t (mix w A) X =
        ∑ i, w i * Time.pair (G.ham g) β t (A i) X := by
    simp only [Time.pair,mix,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]
  rw [he,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun i => |w i| * (2/10^9)) fun i _ => ?_).trans ?_)
  · rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (G.drift hg hi ht hb i hX) (abs_nonneg _)
  rw [← Finset.sum_mul]
  unfold Time.mass at hw
  linarith only [hw]

end Net
end Lattice
end Plaquette
