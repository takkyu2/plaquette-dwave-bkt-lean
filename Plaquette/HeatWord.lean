module

public import Plaquette.Tape
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Arbitrary times from a common vanishing mesh. The total lengths are allowed to vary in this limit. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Filter Topology

def mesh (n : ℕ) : ℝ := (n:ℝ)⁻¹/2

def Segment (H : Sq κ) (t : ℝ) (X : Sq κ) : Prop :=
  ∃ (k : ℕ → ℕ) (Y : ℕ → Sq κ), (∀ n, 0 < k n ∧ Tape H (mesh n) (k n) (Y n)) ∧
    Tendsto (fun n => (k n:ℝ)*(2*mesh n)) atTop (𝓝 t) ∧ Tendsto Y atTop (𝓝 X)

theorem continuous_heat (H : Sq κ) : Continuous (heat H) :=
  by unfold heat; fun_prop

variable {H X Y : Sq κ} {s t : ℝ}

theorem Segment.concat (ha : Segment H s X) (hb : Segment H t Y) :
    Segment H (s+t) (X*Y) := by
  obtain ⟨k,W,hk,hs,hx⟩ := ha
  obtain ⟨l,V,hl,ht,hy⟩ := hb
  refine ⟨fun n => k n + l n,fun n => W n * V n,
    fun n => ⟨add_pos (hk n).1 (hl n).1, (hk n).2.concat (hl n).2⟩,?_,hx.mul hy⟩
  simpa only [Nat.cast_add,add_mul] using hs.add ht

theorem Segment.trace (h : H.IsSymm) (ha : Segment H s X) : X.trace ≤ partition H s := by
  obtain ⟨k,W,hk,hs,hx⟩ := ha
  have ht : Continuous (partition H) := (continuous_heat H).matrix_trace
  exact le_of_tendsto_of_tendsto ((continuous_id.matrix_trace.tendsto _).comp hx)
    ((ht.tendsto _).comp hs) (.of_forall (fun n => (hk n).2.cap h (hk n).1))

variable [Nonempty κ]

theorem Segment.single (H : Sq κ) (ht : 0 ≤ t) (hx : ‖X‖ ≤ 1) :
    Segment H t (X * heat H t) := by
  let k (n : ℕ) := ⌊t*n⌋₊+1
  let d (n : ℕ) := (k n:ℝ)*(2*mesh n)
  have hd : Tendsto d atTop (𝓝 t) := by
    have hs := (tendsto_nat_floor_mul_div_atTop ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have he (n : ℕ) : d n = (⌊t*n⌋₊:ℝ) / (n:ℝ) + (n:ℝ)⁻¹ := by
      unfold d mesh k
      push_cast; ring
    simp_rw [show d = _ from funext he]
    simpa only [add_zero,Function.comp_def] using hs.add hu
  refine ⟨k,fun n => X * heat H (d n),fun n => ⟨Nat.succ_pos _,?_⟩,hd,
    tendsto_const_nhds.mul (((continuous_heat H).tendsto _).comp hd)⟩
  unfold d k
  push_cast
  exact tape_one H (mesh n) hx _

theorem Segment.free (H : Sq κ) (ht : 0 ≤ t) : Segment H t (heat H t) := by
  simpa using Segment.single H ht (X := 1) (by simp)

theorem Segment.mark (H : Sq κ) (hx : ‖X‖ ≤ 1) : Segment H 0 X := by
  simpa only [heat_zero,mul_one] using Segment.single H le_rfl hx

theorem Segment.neg (hx : Segment H s X) : Segment H s (-X) := by
  simpa only [neg_mul,one_mul,zero_add] using
    (Segment.mark H (X := -1) (by simp)).concat hx

theorem Segment.bound (h : H.IsSymm) (hx : Segment H s X) : |X.trace| ≤ partition H s := by
  exact abs_le.mpr ⟨neg_le.mp (by rw [← trace_neg]; exact hx.neg.trace h),hx.trace h⟩

end Time

end Lattice
end Plaquette
