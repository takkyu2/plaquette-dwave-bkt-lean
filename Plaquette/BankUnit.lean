module

public import Plaquette.TwinRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The exact charge sector as an invariant submatrix of the full occupation basis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

abbrev Full (ι : Type) [DecidableEq ι] := Sector ι none
abbrev At (ι : Type) [DecidableEq ι] (k : ℕ) := Sector ι (some k)

def count (i : Full ι) := i.val.card
def put (i : At ι k) : Full ι := ⟨i.val,Or.inl rfl⟩
omit [Fintype ι] in
theorem put_count (i : At ι k) : count (put i) = k :=
  (Option.some.inj (i.property.resolve_left (by simp))).symm
omit [Fintype ι] in
theorem put_inj : Function.Injective (put (ι:=ι) (k:=k)) :=
  fun _ _ h => Subtype.ext (congrArg (fun i : Full ι => i.val) h)

theorem select (k : ℕ) (f : Full ι → ℂ) (h : ∀ i, count i ≠ k → f i = 0) :
    ∑ i, f i = ∑ i : At ι k, f (put i) := by
  rw [← sum_filter_of_ne (p:=fun i => count i = k) (fun i _ hi =>
    not_ne_iff.mp (fun hn => hi (h i hn)))]
  symm
  exact sum_bij (fun i _ => put i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,put_count i⟩)
    (fun _ _ _ _ hi => put_inj hi) (fun i hi =>
    ⟨⟨i.val,Or.inr (congrArg some (mem_filter.mp hi).2.symm)⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

def Invariant (A : CM (Full ι)) := ∀ i j, count i ≠ count j → A i j = 0
def toAt (k : ℕ) (A : CM (Full ι)) : CM (At ι k) := A.submatrix put put

variable {A B : CM (Full ι)}
omit [Fintype ι] in
theorem unit (k : ℕ) : toAt k (1:CM (Full ι)) = 1 := by
  ext i j
  simp only [toAt,submatrix_apply,Matrix.one_apply,put_inj.eq_iff]

theorem Invariant.mul_at (h : Invariant A) (k : ℕ) (B : CM (Full ι)) :
    toAt k (A*B) = toAt k A * toAt k B := by
  ext i j
  rw [toAt,submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  apply select
  intro l hl
  rw [h _ _ (by rwa [put_count,ne_comm]),zero_mul]

end Bank
end Plaquette
