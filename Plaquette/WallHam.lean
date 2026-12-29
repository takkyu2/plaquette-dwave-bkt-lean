module

public import Plaquette.WallParts
public import Plaquette.NormalBeams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The signed Fock identification preserves the full thermal generator, including its scalar offset. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


def thresholdTerms (d : ℕ) (W : Type) [Fintype W] [DecidableEq W] (g : ℝ) :=
  ∑ i : Lines W, g • (post d i ⊗ₖ post d i)

theorem post_cut (g : ℝ) :
    liftR (thresholdTerms d W g) = cut (order : Row d W → ℕ) g 0 := by
  simp only [thresholdTerms,Lines,Fintype.sum_prod_type,Fintype.sum_bool,post,bank,modeOp,
    ite_true,Bool.false_eq_true,ite_false,cut,Pi.add_apply,face,Finset.sum_apply,link,
    Pi.smul_apply,wave,phase_at_zero,one_smul,liftR_sum,liftR_add,liftR_smul]
  simp only [sum_add_distrib]
  abel

theorem wall_rate (a : Layers d W P E) (s : Signs W) {g : ℝ} (hg : 0 ≤ g)
    (z : ℝ) (w : α → ℝ) (hw : ∀ u, 0 ≤ w u) (u : α) :
    (wall a s g z w).rate u = w u •
      (a.piece s g ⊗ₖ (1 : Op (Row d W)) + (1 : Op (Row d W)) ⊗ₖ a.piece s g +
        thresholdTerms d W g - z • 1) := by
  have he (i : Lines W) :
      (wall a s g z w).pass u i ⊗ₖ (wall a s g z w).pass u i =
      w u • (g • (post d i ⊗ₖ post d i)) := by
    simp only [wall,smul_kronecker,kronecker_smul,smul_smul,
      Real.mul_self_sqrt (mul_nonneg (hw u) hg)]
  rw [Slice.rate]
  simp only [he,thresholdTerms,← Finset.smul_sum]
  simp only [wall,smul_kronecker,kronecker_smul,sub_eq_add_neg,add_kronecker,
    kronecker_add,neg_kronecker,kronecker_neg,
    one_kronecker_one]
  module

variable {κ : Type} [Fintype κ] [DecidableEq κ] (a : Layers d W P E) (s : Signs W)
  (f : Row d W ⊕ Row d W ≃ κ)

theorem push_posts (hd : Even d) (g : ℝ) :
    liftR ((port f (alternate d s)).push (thresholdTerms d W g)) = borders f s g 0 := by
  rw [← Signed.real,post_cut,borders_eq hd]

theorem half_axis (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2) (g : ℝ) :
    (port f (alternate d s)).push
      (a.piece s g ⊗ₖ (1 : Op (Row d W)) + (1 : Op (Row d W)) ⊗ₖ a.piece s g) =
      a.axis s f g := by
  rw [map_add,Layers.axis,← a.left_stack,← a.right_stack s f h]
  rfl

theorem wall_push (hd : Even d) (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2)
    {g : ℝ} (hg : 0 ≤ g) {H : Op κ} (hh : liftR H = a.ham s f g 0)
    (z : ℝ) (w : α → ℝ) (hw : ∀ u, 0 ≤ w u) (u : α) :
    (-w u) • (H + z • 1) = (port f (alternate d s)).push ((wall a s g z w).rate u) := by
  have ht : H = -(a.axis s f g + (port f (alternate d s)).push (thresholdTerms d W g)) := by
    have he : liftR H =
        liftR (-(a.axis s f g + (port f (alternate d s)).push (thresholdTerms d W g))) := by
      rw [hh,Layers.ham,Crystal.liftR_neg,liftR_add,push_posts s f hd]
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun he i) j)
  rw [wall_rate a s hg _ _ hw,map_smul,map_sub,map_add,half_axis a s f h,map_smul,map_one,
    ht,neg_smul,← smul_neg,neg_add,neg_neg,sub_eq_add_neg]


end Surface
end Plaquette
