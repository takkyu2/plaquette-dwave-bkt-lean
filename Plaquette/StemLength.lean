module

public import Plaquette.StemPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Charge transport costs at most twice the total number of traversed edges, including multiplicity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

def mass (A : Part n) (j : Current n) := ∑ e ∈ A, |(j e:ℝ)|

theorem mass_sum {α : Type} (A : Part n) (s : Finset α) (g : α → Current n) :
    mass A (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mass A (g i) := by
  simp only [mass,sum_at,Int.cast_sum]
  rw [sum_comm (s:=s)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs ..

theorem single_mass (A : Part n) (e : Bond n) (b : Bool) :
    mass A (Pi.single e (charge b)) ≤ 2 := by
  unfold mass
  by_cases h : e ∈ A
  · rw [sum_eq_single_of_mem e h (fun _ _ h => by simp [Pi.single_eq_of_ne h])]
    cases b <;> norm_num [charge]
  rw [sum_eq_zero (fun f hf => by simp [Pi.single_eq_of_ne (show f ≠ e by
    rintro rfl;contradiction)])]
  norm_num

theorem shift_price (D : ℕ) (A : Part n) (P : Group n) :
    mass A (shift D P) ≤ 2*(D+1:ℕ)*P.card := by
  apply (mass_sum A P (jump D)).trans
  have hl (p : Mark n) : mass A (jump D p) ≤ 2*(D+1:ℕ) := by
    refine (mass_sum A (range (D+1)) _).trans ((sum_le_sum fun i _ =>
      single_mass A (ray p i) p.2.2).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact (sum_le_sum (fun p _ => hl p)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem shift_decay (D : ℕ) (A : Part n) (P : Group n) (u : Current n) :
    Fog.decay A (u + shift D P) ≤
      Real.exp (4*(D+1:ℕ)) ^ P.card * Fog.decay A u := by
  rw [Fog.decay,Fog.decay,← Real.exp_sum,← Real.exp_sum,← Real.exp_nat_mul,
    ← Real.exp_add,Real.exp_le_exp]
  have h (e : Bond n) :
      -2*|((u+shift D P) e:ℝ)| ≤ 2*|(shift D P e:ℝ)| + -2*|(u e:ℝ)| := by
    rw [Pi.add_apply,Int.cast_add]
    linarith only [show |(u e:ℝ)| ≤ |((u e:ℝ)+shift D P e)| + |(shift D P e:ℝ)| by
        simpa using abs_sub ((u e:ℝ)+shift D P e) (shift D P e)]
  refine (sum_le_sum (fun e _ => h e)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hv := shift_price D A P
  unfold mass at hv
  linarith

end Stem
end Plaquette
