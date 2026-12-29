module

public import Plaquette.IMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer the first-mode error to every fixed integer by the two-step recurrence, before taking any limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

def error (x : ℝ) (k : ℤ) := x^2 * (1-ratio x k) - x*k^2/2
def Local (k : ℤ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |error x k| ≤ C

theorem error_add (x : ℝ) (k : ℤ) :
    error x (k+1) = error x (k-1) - (2*k) * (x*(1-ratio x k)) := by
  unfold error
  push_cast
  linarith only [congrArg (fun z => x*z) (ratio_recur x k)]

theorem Local.advance (h : Local (k-1)) (g : Local k) : Local (k+1) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C + |2*(k:ℝ)| * (D+(k:ℝ)^2/2),by positivity,fun x hx => ?_⟩
  have hp : 0 < x := by linarith
  have hk : 0 ≤ 1-ratio x k := sub_nonneg.mpr (ratio_le hp.le _)
  have ht : x * (1-ratio x k) ≤ D + (k:ℝ)^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    have hu := (abs_le.mp (g x hx)).2
    unfold error at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hx hd]
  rw [error_add]
  refine (abs_sub ..).trans (add_le_add (h _ hx) ?_)
  rw [abs_mul,abs_of_nonneg (mul_nonneg hp.le hk)]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem local_nat (n : ℕ) : Local n ∧ Local ((n:ℤ)+1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    refine ⟨⟨0,le_rfl,fun x hx => ?_⟩,⟨10,by norm_num,fun x hx => ?_⟩⟩
    · simp [error,ratio_zero (zero_le_one.trans hx)]
    simpa [error] using first_bound hx
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ⟨ih.2,Local.advance (by rw [add_sub_cancel_right];exact ih.1) ih.2⟩

theorem local_all (k : ℤ) : Local k := by
  obtain ⟨C,hc,h⟩ := (local_nat k.natAbs).1
  refine ⟨C,hc,fun x hx => ?_⟩
  have he : (k.natAbs:ℤ) = k ∨ (k.natAbs:ℤ) = -k := by omega
  specialize h x hx
  rcases he with he|he
  · rwa [he] at h
  simpa [he,error,ratio_symm] using h

theorem exp_neg (hx : 0 ≤ x) : |1-x - Real.exp (-x)| ≤ x^2 := by
  have h : Real.exp (-x)*(1+x) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
    exact Real.add_one_le_exp _
  rw [abs_le]
  constructor <;> nlinarith [Real.add_one_le_exp (-x),sq_nonneg x]

end Circle
end Plaquette
