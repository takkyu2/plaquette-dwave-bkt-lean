module

public import Plaquette.RoseParcel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two quadratic forms, unnormalized in the block index. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}

abbrev Block (S I : Type) := S → Insert I

def total (φ : Form I) (X Y : Block S I) : ℝ := -φ ((∑ s, X s) * ∑ s, Y s)

def same (φ : Form I) (X Y : Block S I) : ℝ := -∑ s, φ (X s * Y s)

def sep (φ : Form I) : Block S I →ₗ[ℝ] Block S I →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => total φ X Y - same φ X Y)
    (by intros; simp only [total,same,Pi.add_apply,Finset.sum_add_distrib,add_mul,map_add]; abel)
    (by intros; simp only [total,same,Pi.smul_apply,← Finset.smul_sum,smul_mul_assoc,map_smul,
      smul_neg,smul_sub])
    (by intros; simp only [total,same,Pi.add_apply,Finset.sum_add_distrib,mul_add,map_add]; abel)
    (by intros; simp only [total,same,Pi.smul_apply,← Finset.smul_sum,mul_smul_comm,map_smul,
      smul_neg,smul_sub])

omit [Fintype I] [DecidableEq I] in
theorem sep_eq (φ : Form I) (X Y : Block S I) :
    sep φ X Y = total φ X Y - same φ X Y := rfl

def tile (U : S → Planes I d) (i j : Cycle d) : Block S I := fun s => wedge (U s i) (U s j)

def near (U : S → Planes I d) (i : Cycle d) : Block S I := fun s => edge (U s) i

def across (U : S → Planes I d) (i : Cycle d) : Block S I := fun s => span (U s) i

def fault (U : S → Planes I d) (i : Cycle d) : Block S I := fun s => defect (U s) i

def pairSpan (U : S → Planes I d) (i : Cycle d) := across U (i+1) + across U i

structure Positive (φ : Form I) (U : S → Planes I d) where
  space : Submodule ℝ (Block S I)
  contains : ∀ i j, tile U i j ∈ space
  good : ∀ X ∈ space, 0 ≤ sep φ X X

end Rose
end Surface
end Plaquette
