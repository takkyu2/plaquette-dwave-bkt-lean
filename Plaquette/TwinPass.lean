module

public import Plaquette.JoinWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Pair the crossing amplitudes in one time slot before taking the continuous-time limit. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem kron_sum (X : Sq κ) (Y : ι → Sq κ) (t : Finset ι) :
    X ⊗ₖ (∑ i ∈ t, Y i) = ∑ i ∈ t, X ⊗ₖ Y i := by
  ext; simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem sum_kron (X : ι → Sq κ) (Y : Sq κ) (t : Finset ι) :
    (∑ i ∈ t, X i) ⊗ₖ Y = ∑ i ∈ t, X i ⊗ₖ Y := by
  ext; simp [Matrix.sum_apply,Finset.sum_mul]

namespace Slice
variable (a : Slice C κ α)

def bulk (u : α) := a.stay u ⊗ₖ a.stay u + ∑ i, a.pass u i ⊗ₖ a.pass u i

omit [Fintype κ] [DecidableEq κ] in
theorem steps (u : α) : (∑ c, a.step u c ⊗ₖ a.step u c) = a.bulk u := by
  have he (c : Fock C) : a.step u c ⊗ₖ a.step u c =
      (if c = ∅ then a.stay u ⊗ₖ a.stay u else 0) +
      ∑ i, if c = {i} then a.pass u i ⊗ₖ a.pass u i else 0 := by
    by_cases hn : c = ∅
    · subst c; simp [step_nil]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    by_cases ht : c.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ht; simp [step_one]
    have hh (i : C) : c ≠ {i} := by rintro rfl; simp at ht
    rw [step_extra _ _ _ (by omega)]
    simp [hh,hn]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp [bulk]

omit [DecidableEq κ] in
theorem pair_steps (u : α) (r : ℝ) (hr : r*r = 1) (X Y U V : Sq κ) :
    ∑ c, (a.step u c * X + if c = ∅ then r • U else 0) ⊗ₖ
      (a.step u c * Y + if c = ∅ then r • V else 0) =
    a.bulk u * (X ⊗ₖ Y) +
      (r • (U ⊗ₖ (a.stay u * Y)) + r • ((a.stay u * X) ⊗ₖ V) + U ⊗ₖ V) := by
  have he (c : Fock C) :
      (a.step u c * X + if c = ∅ then r • U else 0) ⊗ₖ
      (a.step u c * Y + if c = ∅ then r • V else 0) =
      (a.step u c ⊗ₖ a.step u c) * (X ⊗ₖ Y) +
        if c = ∅ then (r • (U ⊗ₖ (a.stay u * Y)) + r • ((a.stay u * X) ⊗ₖ V) +
          U ⊗ₖ V) else 0 := by
    rw [← mul_kronecker_mul]
    by_cases hc : c = ∅
    · subst c
      simp only [step_nil,ite_true,add_kronecker,kronecker_add,smul_kronecker,
        kronecker_smul,smul_add,smul_smul,hr,one_smul]
      abel
    · simp [hc]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← Finset.sum_mul,steps]

end Slice

end Surface
end Plaquette
