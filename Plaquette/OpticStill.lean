module

public import Plaquette.OpticCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The bare transverse spin moves only under the incident inter-molecular hopping. -/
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

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

variable [Fintype I] [DecidableEq E] [Nonempty κ]
variable {g t r : ℝ}

omit [Nonempty κ] in
theorem east_pass (g : ℝ) (i : I) :
    Commute (heat (cut F g i) t) (G.east i) := by
  rw [split_heat]
  exact (show Commute (heat (rest F g i) t) (G.east i) from rest_comm F g i t _).mul_left
    (((G.local_comm i i).smul_left _).exp_left)

theorem east_move (hg : 0 ≤ g) (hi : g ≤ 1/10^120) (ht : 0 ≤ t) (hs : t ≤ 10^23)
    (i : I) :
    Estimate (F.total g) t (1/10^89)
      (heat (F.total g) t * G.east i - G.east i * heat (F.total g) t) := by
  have he := (cut_flow F hg ht i).error
  have hm := Estimate.insert (F.total g) (G.east_norm i)
  have ha := he.times hm
  have hb := hm.times he
  rw [add_zero,Matrix.sub_mul,(east_pass F g i).eq] at ha
  rw [zero_add,Matrix.mul_sub] at hb
  have hh := ha.minus hb
  rw [sub_sub_sub_cancel_right] at hh
  exact hh.mono (by linarith only [weak_growth hg hi ht hs])

theorem shift_error {H X Y : Sq κ} {β a b : ℝ} (h : H.IsSymm)
    (hx : Estimate H t a (heat H t * X - X * heat H t)) (hy : ‖Y‖ ≤ b)
    (ht : t ≤ β) :
    |Time.state H β (X * Y) - Time.pair H β t X Y| ≤ a*b := by
  have hv := ((Estimate.free H (sub_nonneg.mpr ht)).times hx).times (Estimate.insert H hy)
  rw [add_zero,sub_add_cancel,one_mul] at hv
  have he := hv.trace_ratio h
  rw [Matrix.mul_sub,← Matrix.mul_assoc _ (heat H t),← heat_add,sub_add_cancel,
    ← Matrix.mul_assoc _ X (heat H t),Matrix.sub_mul,trace_sub,sub_div,
    Matrix.mul_assoc (heat H β)] at he
  exact he

end Optic
end Mol
end Plaquette
