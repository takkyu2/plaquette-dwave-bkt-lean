module

public import Plaquette.TideBetween
public import Plaquette.RoseBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Weighted sums of two insertions and their ordered matrix elements. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

def smear (e : I ↪ J) (u : Line I) : Insert J := ∑ i, u i • tag (e i)

def weigh {M : Type} [AddCommMonoid M] [Module ℝ M] (E : I → I → M) (u v : Line I) :=
  ∑ i, ∑ j, u i • v j • E i j

omit [DecidableEq I] [Fintype J] in
theorem smear_mul (e : I ↪ J) (u v : Line I) :
    smear e u * smear e v = weigh (mark e) u v := by
  rw [smear,smear,Finset.sum_mul]
  simp only [weigh, mark, Finset.mul_sum, smul_mul_assoc,mul_smul_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _

omit [DecidableEq I] [Fintype J] in
theorem four_sum {φ : Form J} {E : I → I → Sq κ} {M N : Sq κ}
    (h : ∀ i j x y, φ (mark e i j * mark g x y) =
      (E i j * M * E x y * N).trace / Z)
    (u v a b : Line I) :
    φ ((smear e u * smear e v) * (smear g a * smear g b)) =
      (weigh E u v * M * weigh E a b * N).trace / Z := by
  simp only [smear_mul,weigh,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,h,trace_sum,trace_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]


end Tide
end Surface
end Plaquette
