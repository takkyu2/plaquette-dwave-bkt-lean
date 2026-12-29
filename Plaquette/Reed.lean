module

public import Plaquette.FirthTour
public import Plaquette.BellFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A homogeneous closed determinant inequality that survives each unnormalised limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
namespace Reed
open Harmonic Coarse.Background Coarse.Choices Coarse.Firth Coarse.Glen Circuit Filter Topology

variable {n j k l d r L N m : ℕ} {X Y : Label n} {o x y : Site n}
    {s h a t z ε δ E : ℝ} {D : Background n} {u v : Winding} {b : Bool}
    {α : Type} {C : Circuit n α} {f g : α → ℝ}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding} {G : Bool → Bool → α → ℝ}


def det (t : ℝ) (x : Bool → Bool → ℂ) (y : ℂ) :=
  ‖Canopy.cycle x‖ ≤ t*‖y‖^2

namespace det
variable {U : Bool → Bool → ℂ} {w : ℂ}

theorem div (hw : w ≠ 0) :
    det t U w ↔ ‖Canopy.cycle (fun i j => U i j/w)‖ ≤ t := by
  have h : Canopy.cycle (fun i j => U i j/w) = Canopy.cycle U / w^2 := by
    rw [Canopy.cycle,Canopy.cycle,div_mul_div_comm,div_mul_div_comm,← sub_div,sq]
  rw [det,h,norm_div,norm_pow,div_le_iff₀ (by positivity)]

theorem mul (h : det t U w) (c : ℂ) : det t (fun i j => c*U i j) (c*w) := by
  have hp : Canopy.cycle (fun i j => c*U i j) = c^2*Canopy.cycle U := by
    unfold Canopy.cycle
    ring
  rw [det,hp,norm_mul,norm_pow,norm_mul,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pass {V : ℕ → Bool → Bool → ℂ} {v : ℕ → ℂ}
    (h : ∀ k, det t (V k) (v k))
    (hu : ∀ i j, Tendsto (fun k => V k i j) atTop (𝓝 (U i j)))
    (hw : Tendsto v atTop (𝓝 w)) : det t U w :=
  le_of_tendsto_of_tendsto'
    (((hu false false).mul (hu true true)).sub ((hu false true).mul (hu true false))).norm
    ((hw.norm.pow 2).const_mul t) h

end det

theorem pay_ne (a z : ℝ) (x y : Site n) (v : Winding) :
    (Circuit.pay a z x y v:ℂ) ≠ 0 :=
  Complex.exp_ne_zero _

end Reed
end Seed
end Plaquette
