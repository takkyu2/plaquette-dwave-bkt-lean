module

public import Plaquette.CanopyRaw
public import Plaquette.CanopyCut
public import Plaquette.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform components are paid by absolute summation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] [DecidableEq T] {r : T → T} {c : Bool → T → ℂ}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α}
    {D : ℝ} {a : Fin n} {b : Cycle d}


def mass (c : Bool → T → ℂ) (P : ℝ) (v : Part → ℝ) : ℝ :=
  ∑ i, (P * ∑ t, ‖c i.1 t‖) * |v i|

omit [DecidableEq T] in
theorem base (v z : Part → ℝ) (c : Bool → T → ℂ) {P : ℝ} (hp : 0 ≤ P) :
    (∑ j, P * ‖value (n:=n) (d:=d) v (fun i _ => z i) c j‖) ≤
      volume n d * mass c P v := by
  have hz (i : Part) (x : Grid n d) : lap (fun _ => z i) x = 0 := by simp [lap,dir,bondAt]
  have hh (x : Grid n d) :
      (∑ t, P * ‖value v (fun i _ => z i) c (x,t)‖) ≤ mass c P v := by
    unfold value
    simp only [hz,add_zero]
    refine (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp)).trans ?_
    simp only [norm_mul,mask_norm,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum,mass]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun i _ => by simp [Finset.sum_mul,mul_assoc])
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun x _ => hh x).trans_eq (by simp [volume])

end Canopy
end Crystal
end Plaquette
