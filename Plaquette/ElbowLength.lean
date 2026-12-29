module

public import Plaquette.ElbowSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Total variation cost of the simultaneous pair-current shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Stem (mass mass_sum)
theorem cost_one (A : Part n) (D : ℕ) (p : Stem.Mark n) :
    mass A (Stem.jump D p) ≤ 2*(D+1:ℕ) := by
  simpa [Stem.shift] using Stem.shift_price D A {p}

theorem combined (A : Part n) (l : Form) (p : Mark n) :
    mass A (jump l p) ≤ 2*(l.length:ℝ) := by
  have h : mass A (jump l p) ≤ mass A (Stem.jump l.left p.1) +
      mass A (Stem.jump l.right (other l p)) := by
    unfold jump mass
    rw [← sum_add_distrib]
    exact sum_le_sum fun e _ => by rw [Pi.add_apply,Int.cast_add];exact abs_add_le ..
  refine h.trans ((add_le_add (cost_one ..) (cost_one ..)).trans_eq ?_)
  simp only [Form.length,Nat.cast_add,mul_add]

theorem shift_price (l : Form) (A : Part n) (P : Group n) :
    mass A (shift l P) ≤ 2*(l.length:ℝ)*P.card := by
  apply (mass_sum A P (jump l)).trans
  exact (sum_le_sum (fun p _ => combined A l p)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem shift_decay (l : Form) (A : Part n) (P : Group n) (u : Current n) :
    Fog.decay A (u + shift l P) ≤
      Real.exp (4*(l.length:ℝ)) ^ P.card * Fog.decay A u := by
  rw [Fog.decay,Fog.decay,← Real.exp_sum,← Real.exp_sum,← Real.exp_nat_mul,
    ← Real.exp_add,Real.exp_le_exp]
  have h (e : Bond n) :
      -2*|((u+shift l P) e:ℝ)| ≤ 2*|(shift l P e:ℝ)| + -2*|(u e:ℝ)| := by
    rw [Pi.add_apply,Int.cast_add]
    linarith only [show |(u e:ℝ)| ≤ |((u e:ℝ)+shift l P e)| + |(shift l P e:ℝ)| by
        simpa using abs_sub ((u e:ℝ)+shift l P e) (shift l P e)]
  refine (sum_le_sum (fun e _ => h e)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hv := shift_price l A P
  unfold mass at hv
  linarith

end Elbow
end Plaquette
