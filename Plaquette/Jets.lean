module

public import Plaquette.BlockLimit
public import Plaquette.SplitTags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The full electronic generator with finitely many external odd labels. Each label is used at most once. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


variable {α : Type}

abbrev Table (κ ι : Type) := Fock ι → Sq κ

def origin (κ ι : Type) [DecidableEq κ] [DecidableEq ι] : Table κ ι :=
  fun s => if s = ∅ then 1 else 0

def driving (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) : Table κ ι →L[ℝ] Table κ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X s => H * X s + ∑ i ∈ s, signAt o i s • (F i * X (s.erase i))
      map_add' := by
        intro X Y; funext s
        simp only [Pi.add_apply,mul_add,smul_add,sum_add_distrib]
        abel
      map_smul' := by
        intro r X; funext s
        simp only [Pi.smul_apply,RingHom.id_apply,Matrix.mul_smul,smul_comm r,
          smul_add,Finset.smul_sum] }

theorem drive (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (X : Table κ ι) (s : Fock ι) :
    driving H o F X s = H * X s + ∑ i ∈ s, signAt o i s • (F i * X (s.erase i)) := rfl

def jets (H : α → Sq κ) (o : ι → ℕ) (F : ι → α → Sq κ) :
    List α → Table κ ι
  | [] => origin κ ι
  | u::l => integrate (driving (H u) o (fun i => F i u)) (jets H o F l)

def mergeTags (κ : Type) (p : ι → Bool) (o : ι → ℕ) :
    PairTable κ ι →ₗ[ℝ] Table κ ι where
  toFun X s := shuffle p o s • X (leftTags p s) (rightTags p s)
  map_add' := by intro X Y; funext s; simp [smul_add]
  map_smul' := by intro r X; funext s; simp [smul_comm r]

omit [DecidableEq κ] [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem merge_apply (p : ι → Bool) (o : ι → ℕ) (X : PairTable κ ι) (s : Fock ι) :
    mergeTags κ p o X s = shuffle p o s • X (leftTags p s) (rightTags p s) := rfl

omit [Fintype κ] [Fintype ι] in
theorem merge_start (p : ι → Bool) (o : ι → ℕ) :
    mergeTags κ p o (startPair κ ι) = origin κ ι := by
  funext s
  by_cases he : s = ∅
  · subst s; simp [merge_apply,shuffle,leftTags,rightTags,startPair,origin]
  have hh : ¬(leftTags p s = ∅ ∧ rightTags p s = ∅) := by
    rintro ⟨h,k⟩
    have ht := tags_union p s
    rw [h,k,union_empty] at ht
    exact he ht.symm
  rw [merge_apply,startPair,ite_eq_right hh,smul_zero,origin,ite_eq_right he]

def chooseSide (p : ι → Bool) (L R : ι → Sq κ) := fun i => if p i then R i else L i


end Surface
end Plaquette
