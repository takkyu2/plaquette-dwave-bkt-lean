module

public import Plaquette.SectorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite collection of winding sectors certifies an interval for the complete static response, uniformly over particle number. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


def fee (s : ℝ) := 2 * (1-Real.exp (-s))⁻¹ - 1

theorem sum_shell {s : ℝ} (hs : 0 < s) :
    HasSum (fun i : ℤ => Real.exp (|(i:ℝ)| * (-s))) (fee s) := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-s)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hh : HasSum (fun n : ℕ => Real.exp ((n:ℝ)*(-s))) (1-Real.exp (-s))⁻¹ := by
    simpa only [Real.exp_nat_mul] using h
  let f := fun i : ℤ => Real.exp (|(i:ℝ)| * (-s))
  have hp : HasSum (fun n : ℕ => f n) (1-Real.exp (-s))⁻¹ := by simpa [f] using hh
  have hn : HasSum (fun n : ℕ => f (-n)) (1-Real.exp (-s))⁻¹ := by simpa [f] using hh
  simpa [f,fee,two_mul] using HasSum.of_nat_of_neg (f:=f) hp hn

theorem mass_point {m : ℤ} {p x : ℝ} (h : |x| ≤ allowance p * Real.exp (-2*|(m:ℝ)|)) :
    |((m:ℝ)/2)^2 * x| ≤ allowance p * Real.exp (-|(m:ℝ)|) := by
  have he : ((m:ℝ)/2)^2 ≤ Real.exp |(m:ℝ)| := by
    have ht := Real.pow_div_factorial_le_exp _ (abs_nonneg (m:ℝ)) 2
    norm_num [sq_abs,Nat.factorial] at ht
    nlinarith [sq_nonneg (m:ℝ)]
  rw [abs_mul,abs_sq]
  refine (mul_le_mul he h (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

def partialMass (a : ℤ → ℝ) (N : ℕ) :=
  ∑ m ∈ Icc (-(N:ℤ)) N, ((m:ℝ)/2)^2 * a m

def remainder (p : ℝ) (N : ℕ) := allowance p * Real.exp (-(N:ℝ)/2) * fee (1/2)

theorem remainder_bound {p v : ℝ} {a : ℤ → ℝ}
    (h : ∀ m, |a m| ≤ allowance p * Real.exp (-2*|(m:ℝ)|))
    (hs : HasSum (fun m : ℤ => ((m:ℝ)/2)^2 * a m) v) (N : ℕ) :
    |v - partialMass a N| ≤ remainder p N := by
  let S := Icc (-(N:ℤ)) (N:ℤ)
  let f := fun m : ℤ => ((m:ℝ)/2)^2 * a m
  let g := fun m => if m ∈ S then f m else 0
  have hg : HasSum g (partialMass a N) := by
    have he : partialMass a N = ∑ m ∈ S, g m :=
      sum_congr rfl (fun m hm => (ite_eq_left_iff.mpr (fun hn => False.elim (hn hm))).symm)
    rw [he]
    exact hasSum_sum_of_ne_finset_zero (fun _ hu => ite_eq_right hu)
  have h₁ := hs.sub hg
  have h₂ := (sum_shell (s:=1/2) (by norm_num)).mul_left (allowance p * Real.exp (-(N:ℝ)/2))
  have ht (m : ℤ) : |f m - g m| ≤ allowance p * Real.exp (-(N:ℝ)/2) *
      Real.exp (|(m:ℝ)| * -(1/2)) := by
    have hp := allowance_pos p
    by_cases hm : m ∈ S
    · rw [show g m = f m from ite_eq_left hm,sub_self,abs_zero]
      positivity
    have hn : (N:ℝ) ≤ |(m:ℝ)| := by
      have hu : ¬ |m| ≤ (N:ℤ) := fun h => hm (mem_Icc.mpr (abs_le.mp h))
      exact_mod_cast (not_le.mp hu).le
    rw [show g m = 0 from ite_eq_right hm,sub_zero,mul_assoc,← Real.exp_add]
    exact (mass_point (h m)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le)
  exact abs_le.mpr ⟨neg_le.mp (hasSum_le (fun m => neg_le_abs _ |>.trans (ht m)) h₁.neg h₂),
    hasSum_le (fun m => (le_abs_self _).trans (ht m)) h₁ h₂⟩

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem static_interval (hk : valid (Mode n P) k) (hβ : 0 < β) (i : Bool) (N : ℕ) :
    |β * stiffness c n k β i - partialMass (proportion (n:=n) c k β i) N| ≤
      remainder (bare c β) N :=
  remainder_bound (winding_bound c n k β i hk hβ.le) (mass_response c k β hk hβ.ne' i) N

end Harmonic
end Plaquette
