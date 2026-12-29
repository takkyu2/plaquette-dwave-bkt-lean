module

public import Plaquette.RoseDot
public import Plaquette.RoseResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single commutator controls the error in replacing the four-point function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {E κ C α : Type} [Fintype κ] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {l : List α} {f : E → Bool → Signal C α}
    {q : ℝ} {u v : Line E} {n : ℕ}

omit [DecidableEq E] in
theorem press_comm (l : List α) (f : E → Bool → Signal C α) (u v : Line E) (n : ℕ) :
    Commute (press l f u n) (press l f v n) := by
  unfold press
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((commute_pair ..).smul_left _).smul_right _

theorem turn (A : Sq κ) (x y : κ → ℝ) : (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [dotProduct_mulVec,← mulVec_transpose]

theorem swap [DecidableEq κ] {A B G D : Sq κ}
    (h : Commute B D) (x : κ → ℝ) {Q : ℝ} (ha : ‖liftR (shift A D)‖ ≤ Q) :
    |(A *ᵥ G *ᵥ x) ⬝ᵥ (B *ᵥ D *ᵥ x) - ((Bᵀ*A * (Dᵀ*G)) *ᵥ x) ⬝ᵥ x| ≤
      Q * (((G *ᵥ x) ⬝ᵥ (G *ᵥ x) + (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) / 2) := by
  have he := dot_estimate (shift A D) (G *ᵥ x) (B *ᵥ x) ha
  rw [shift,sub_mulVec,sub_dotProduct,← mulVec_mulVec,turn,← mulVec_mulVec] at he
  rw [mulVec_mulVec _ B,h.eq]
  simp only [← mulVec_mulVec,turn]
  exact he

end Rose
end Surface
end Plaquette
