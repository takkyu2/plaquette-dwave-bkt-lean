module

public import Plaquette.TideCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The full space of linear combinations of simultaneous plane currents. -/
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

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

abbrev Coef (d : ℕ) := Cycle d × Cycle d → ℝ

def assemble (V : S → Planes J d) : Coef d →ₗ[ℝ] Block S J where
  toFun c s := ∑ i : Cycle d × Cycle d, c i • tile V i.1 i.2 s
  map_add' a b := by funext s; simp [add_smul,sum_add_distrib]
  map_smul' z a := by funext s; simp [mul_smul,Finset.smul_sum]

def assembleMat (U : Planes I d) (E : I → I → Sq κ) (c : Coef d) : Sq κ :=
  ∑ i : Cycle d × Cycle d, c i • Current E (U i.1) (U i.2)

theorem contains (V : S → Planes J d) (i j : Cycle d) :
    tile V i j ∈ LinearMap.range (assemble V) := by
  refine ⟨fun k => if k = (i,j) then 1 else 0, ?_⟩
  funext s
  simp [assemble,ite_smul]

omit [DecidableEq I] in
theorem Transport.trace_eq (h : Transport V f U) {s t : S} {M N : Sq κ}
    (hI : Interval φ (f s) (f t) E Z M N) (c : Coef d) :
    φ (assemble V c s * assemble V c t) =
      (assembleMat U E c * (M * Mᵀ) * assembleMat U E c * (N * Nᵀ)).trace / Z := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,assembleMat,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,map_sum,map_smul,h.two hI,trace_sum,trace_smul,
    smul_eq_mul,Finset.sum_div,mul_div_assoc]

omit [DecidableEq I] [Fintype κ] [DecidableEq κ] in
theorem skew_sum (h : ∀ i j, (Current E (U i) (U j))ᵀ = -Current E (U i) (U j))
    (c : Coef d) : (assembleMat U E c)ᵀ = -assembleMat U E c := by
  simp only [assembleMat,Matrix.transpose_sum,transpose_smul,h,smul_neg,sum_neg_distrib]

end Tide
end Surface
end Plaquette
