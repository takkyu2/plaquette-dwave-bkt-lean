module

public import Plaquette.TideFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Opposite parities of the two real combinations give a skew matrix. -/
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

variable {ρ : α → α} [Nonempty κ]

omit [DecidableEq I] in
theorem weigh_tr (hc : Clock H l ρ) {u v : Line I} {r q : ℝ}
    (hu : Parity ρ F u r) (hv : Parity ρ F v q) :
    (weigh (entry H l F) u v)ᵀ = q • r • weigh (entry H l F) u v := by
  simp only [weigh,Matrix.transpose_sum,transpose_smul,entry_tr hc]
  calc
    _ = q • ∑ i, ∑ j, u i • v j • pair H l (back ρ (F i)) (F j) := by
      rw [Finset.smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.smul_sum,← Finset.smul_sum,hv _ (test_right H l (back ρ (F i))),smul_comm (u i)]
    _ = _ := by
      congr 1
      rw [sum_comm,sum_comm (f:=fun i j => u i • v j • entry H l F i j),Finset.smul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [entry,smul_comm (u _) (v j),← Finset.smul_sum]
      rw [hu _ (test_left H l (F j)),smul_comm (v j)]

omit [DecidableEq I] in
theorem current_tr (hc : Clock H l ρ)
    (h0 : ∀ i, Parity ρ F (U i false) (-1)) (h1 : ∀ i, Parity ρ F (U i true) 1)
    (i j : Cycle d) :
    (Current (entry H l F) (U i) (U j))ᵀ = -Current (entry H l F) (U i) (U j) := by
  rw [Current,transpose_sub,weigh_tr hc (h0 i) (h1 j),weigh_tr hc (h1 i) (h0 j),
    one_smul,one_smul,neg_one_smul,neg_one_smul]
  abel

end Tide
end Surface
end Plaquette
