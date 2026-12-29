module

public import Plaquette.BankGen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Disintegrate a finite grand trace by the exact number of occupied spin orbitals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

def counts (ι : Type) [Fintype ι] := range (Fintype.card ι + 1)
theorem mem_counts (i : Full ι) : count i ∈ counts ι :=
  mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))

omit [DecidableEq ι] in
theorem charge_ok (hk : k ∈ counts ι) : valid ι (some k) :=
  fun _ e => Option.some.inj e ▸ Nat.le_of_lt_succ (mem_range.mp hk)

theorem full_ok (ι : Type) [Fintype ι] : valid ι none := fun _ e => by contradiction

theorem decompose (f : ℕ → ℂ) (A : CM (Full ι)) :
    ∑ i, f (count i) * A i i =
      ∑ k ∈ counts ι, f k * (toAt k A).trace := by
  have ht (k : ℕ) : (toAt k A).trace = ∑ i, if count i = k then A i i else 0 := by
    rw [select k _ (by intro i hi;simp [hi])]
    simp [Matrix.trace,toAt,put_count]
  simp_rw [ht,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [mul_ite,mem_counts]

theorem decompose_mul (f : ℕ → ℂ) (A B : CM (Full ι)) (h : Invariant A) :
    (A * (diagonal (fun i => f (count i)) * B)).trace =
      ∑ k ∈ counts ι, f k * (toAt k A * toAt k B).trace := by
  have he : A * diagonal (fun i => f (count i)) = diagonal (fun i => f (count i)) * A := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases hj : count i = count j
    · rw [hj,mul_comm]
    rw [h _ _ hj,zero_mul,mul_zero]
  simp_rw [← h.mul_at]
  rw [← decompose,← Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.trace]
  exact sum_congr rfl fun _ _ => diagonal_mul ..

end Bank
end Plaquette
