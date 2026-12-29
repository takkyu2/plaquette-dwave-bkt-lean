module

public import Plaquette.OpticBinTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Centered insertions with finite heat intervals reserved on both sides. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

variable {H X Y : Sq κ} {β s t r a b : ℝ}
def centered (H : Sq κ) (t : ℝ) (X : Sq κ) := buffer H (-t/2) X
def Held (H : Sq κ) (r a : ℝ) (X : Sq κ) :=
  Estimate H (r+r) a (buffer H r X)

theorem centered_tr (h : H.IsSymm) (t : ℝ) (X : Sq κ) :
    (centered H t X)ᵀ = centered H t Xᵀ := by
  simp only [centered,buffer,transpose_mul,heat_tr,h.eq,Matrix.mul_assoc]

theorem buffer_twice (H X : Sq κ) (u v : ℝ) :
    buffer H u (buffer H v X) = buffer H (u+v) X := by
  rw [buffer,buffer,buffer,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,
    Matrix.mul_assoc _ (heat H v),← heat_add,add_comm v u]

theorem held_of_error (h : Estimate H (r+t+r) a (buffer H r (X - buffer H (t/2) Y))) :
    Held H (r+t/2) a (centered H t X - Y) := by
  have he (u : ℝ) (Z W : Sq κ) : buffer H u (Z-W) = buffer H u Z - buffer H u W := by
    rw [buffer,buffer,buffer,mul_sub,sub_mul]
  rw [he,buffer_twice] at h
  rw [Held,he,centered,buffer_twice,show r+t/2 + -t/2 = r by ring,
    show r+t/2+(r+t/2) = r+t+r by ring]
  exact h

theorem held_of_block (h : Estimate H t a X) : Held H (t/2) a (centered H t X) := by
  rw [Held,centered,buffer_twice,add_halves,show t/2 + -t/2=0 by ring,buffer,heat_zero,one_mul,mul_one]
  exact h

theorem heat_scale (H : Sq κ) (s t : ℝ) : heat (s • H) t = heat H (t*s) := by
  rw [heat,heat,smul_smul,neg_mul]

theorem pair_scale (H : Sq κ) (β t : ℝ) (hs : 0 < s) (X Y : Sq κ) :
    Time.pair (s • H) (β/s) t X Y = Time.pair H β (t*s) X Y := by
  simp only [Time.pair,partition,heat_scale,sub_mul,div_mul_cancel₀ _ hs.ne']

variable [Nonempty κ]

theorem Held.instant (h : ‖X‖ ≤ a) : Held H 0 a X := by
  rw [Held,zero_add,buffer,heat_zero,one_mul,mul_one];exact Estimate.insert H h

theorem Held.bound (hx : Held H r a X) (hy : Held H s b Y) (hh : H.IsSymm)
    (ht : r+s ≤ t) (hu : r+s ≤ β-t) :
    |Time.pair H β t X Y| ≤ a*b := by
  have hf := Estimate.free H (sub_nonneg.mpr hu)
  have hg := Estimate.free H (sub_nonneg.mpr ht)
  unfold Held buffer at hx hy
  have he := ((hf.times hx).times hg).times hy
  rw [show β-t-(r+s)+(r+r)+(t-(r+s))+(s+s)=β by ring,one_mul,mul_one] at he
  have hz := he.trace_ratio hh
  rw [← Matrix.mul_assoc _ _ (heat H s),trace_mul_comm] at hz
  simp only [← Matrix.mul_assoc,← heat_add] at hz
  rw [show s+(β-t-(r+s)+r) = β-t by ring,Matrix.mul_assoc _ (heat H r),
    ← heat_add,Matrix.mul_assoc _ (heat H (r+(t-(r+s)))),← heat_add,
    show r+(t-(r+s))+s=t by ring] at hz
  exact hz

end Optic
end Mol
end Plaquette
