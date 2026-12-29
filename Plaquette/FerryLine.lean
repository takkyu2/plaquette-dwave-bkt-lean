module

public import Plaquette.FerryBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform nonzero amplitude for each endpoint move, preserving the full disk of marked coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

def cost (a : ℝ) := (1 + spare a / small a) * Real.exp (rate a)
def tap (a : ℝ) := (cost a)⁻¹

theorem cost_pos (ha : Big a) : 0 < cost a := by
  have := spare_nn ha
  have := small_pos ha
  unfold cost;positivity

theorem tap_pos (ha : Big a) : 0 < tap a := inv_pos.mpr (cost_pos ha)

theorem control (ha : Big a) (he : e ∈ A) (hc : |c| = 1)
    (hf : Seed.Coat.budget a F) (N : ℕ) :
    ∑ u ∈ box A N, |merge a e F A (u - Pi.single e c)| * bill (rate a) A u ≤
       small a ^ A.card * cost a := by
  refine (shift_cost ha he hc N (merge a e F A)).trans ?_
  rw [cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (merge_cost hf ha he _) (Real.exp_pos _).le

theorem kept (ha : Big a) (hc : |c| = 1) (hδ : δ ∈ Set.Icc 0 (tap a))
    (hf : Seed.Coat.budget a F) : Seed.Coat.budget a (move a δ e c F) := by
  intro A N
  by_cases he : e ∈ A
  · simp only [move,ite_eq_left he,abs_mul,abs_of_nonneg hδ.1,mul_assoc,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (control ha he hc hf N) hδ.1).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (pow_nonneg (small_pos ha).le _)
      (by simpa [tap,(cost_pos ha).ne'] using mul_le_mul_of_nonneg_right hδ.2 (cost_pos ha).le)
  simpa only [move,ite_eq_right he] using hf A N

def complexMove (a δ : ℝ) (e : Bond n) (c : ℤ) (P : Part n → Current n → ℂ)
    (A : Part n) (u : Current n) : ℂ :=
  let v := u - Pi.single e c
  if e ∈ A then δ * (P A v + base a (v e) * P (A.erase e) (cut (A.erase e) v)) else P A u

variable {p q : ℝ → Errors n} {P Q : ℂ → Part n → Current n → ℂ}

theorem line (ha : Big a) (hc : |c| = 1) (hδ : δ ∈ Set.Icc 0 (tap a))
    (hf : Mist.Line r a p P) :
    Mist.Line r a (fun t => move a δ e c (p t)) (fun z => complexMove a δ e c (P z)) := by
  refine ⟨hf.pos,fun A b => ?_,fun t ht A b => ?_,fun z hz A N => ?_,fun t ht => input (hf.data t ht)⟩
  · by_cases he : e ∈ A
    · simp only [complexMove,ite_eq_left he]
      exact (differentiableOn_const _).mul
        ((hf.smooth _ _).add ((differentiableOn_const _).mul (hf.smooth _ _)))
    simpa only [complexMove,ite_eq_right he] using hf.smooth A b
  · simp only [complexMove,hf.line _ ht,move,merge,apply_ite Complex.ofReal,
      Complex.ofReal_add,Complex.ofReal_mul]
  refine le_trans (sum_le_sum fun u _ => ?_) (kept (e:=e) ha hc hδ (hf.cost _ hz) A N)
  refine mul_le_mul_of_nonneg_right ?_ (bill_pos ..).le
  rw [abs_norm]
  by_cases he : e ∈ A
  · simp only [complexMove,move,merge,ite_eq_left he]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,base,abs_of_nonneg (Theta.bell_nonneg _ _)]
    exact le_abs_self _
  simp [move,complexMove,he]

end Ferry
end Plaquette
