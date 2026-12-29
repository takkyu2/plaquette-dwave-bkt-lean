module

public import Plaquette.CellTotal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for the one-vertex exponent and the four-site energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

theorem by_scale (ha : |a| ≤ b) (hx : ‖X‖ ≤ c) : ‖a • X‖ ≤ b*c := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ha hx (norm_nonneg _) ((abs_nonneg _).trans ha)

def blockPrice := ‖unitEdges.mat‖ + ‖diagEdges.mat‖ + 3*‖doubles.mat‖ + 2*‖electrons.mat‖ + 10

theorem blockPrice_pos : 0 < blockPrice := by unfold blockPrice; positivity

theorem base_cost (h : Matches l U d) : ‖base l U d‖ ≤ blockPrice := by
  obtain ⟨hu,hU,hd,hD⟩ := (box_eq _ _).mp h.parameters
  have hv : |mu l.X l.Y| ≤ 2 := by
    rw [mu,abs_le]; constructor <;> linarith [h.xhi,h.xlo,h.yhi,h.ylo]
  have he : |bottom l.X l.Y + 0| ≤ 10 := by
    rw [bottom,abs_le]; constructor <;> linarith [h.xhi,h.xlo,h.yhi,h.ylo]
  have h₁ := by_scale (show |d| ≤ 1 by rw [abs_le];constructor <;>linarith) (le_refl ‖diagEdges.mat‖)
  have h₂ := by_scale (show |U| ≤ 3 by rw [abs_le];constructor <;>linarith) (le_refl ‖doubles.mat‖)
  have h₃ := by_scale hv (le_refl ‖electrons.mat‖)
  have h₄ := by_scale he (norm_one (α:=Op Orb)).le
  rw [one_mul] at h₁
  rw [mul_one] at h₄
  exact minus_cap (minus_cap (plus_cap (plus_cap le_rfl h₁) h₂) h₃) h₄

omit [DecidableEq J] in
theorem core_cost (M : Tag J → Rep κ) (h : Matches l U d) :
    ‖core M l U d‖ ≤ Fintype.card (Tag J) * blockPrice :=
  sum_norm fun i => (embedded_norm (M i).atSite (fun _ => ((M i).tr _).symm) _).trans (base_cost h)

def enginePrice (J : Type) [Fintype J] := pop J * 6400

theorem engine_cost (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (h : Setting t q w r γ) : ‖engine J t q γ‖ ≤ enginePrice J := by
  have ht : |t/2| ≤ 400 := by rw [abs_le];constructor <;> linarith [h.high,h.cap]
  have hq : |q| ≤ 800 := by rw [abs_le];constructor <;> linarith [h.pos,h.cap,h.easy]
  have hv : |t+q| ≤ 1600 := by rw [abs_le];constructor <;> linarith [h.high,h.pos,h.cap,h.easy]
  have hγ : |γ| ≤ 1 := by linarith [h.inside]
  have h₁ : |(t+q)*γ| ≤ 1600 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hγ).trans hv
  have h₂ : |(t+q)*γ^2| ≤ 1600 := by
    rw [sq,← mul_assoc,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hγ).trans h₁
  have u := fun b => (norm_group J b _).trans norm_up
  have v := fun b => (norm_group J b _).trans norm_down
  have z := fun b => (norm_group J b _).trans norm_axial
  rw [engine,Crown.cross,group_tr,group_tr,up_tr]
  refine by_scale (abs_of_pos (pop_pos J)).le ?_
  exact (minus_cap (plus_cap (minus_cap (by_scale ht (plus_cap
    (product_le (u false) (v true)) (product_le (v false) (u true))))
    (by_scale hq (product_le (z false) (z true)))) (by_scale h₁ (plus_cap (z false) (z true))))
    (by_scale h₂ (norm_one (α:=Double J)).le)).trans (by norm_num)

end Cellar
end Plaquette
