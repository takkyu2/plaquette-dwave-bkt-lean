module

public import Plaquette.OpticGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Any insertion vanishing after the local cut and two ground projections has small protected cost. -/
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

def buffer (H : Sq κ) (r : ℝ) (X : Sq κ) := heat H r * X * heat H r

theorem vanish_at (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23) (ht : 0 ≤ t) (hs : t ≤ 10^23)
    {i : I} {a : ℝ} {X Y : Sq κ} (ha : a ≤ 10^6)
    (hx : Splice (F.total g) (7000*g) t a X Y)
    (hy : G.gate i * Y * G.gate i = 0) :
    Estimate (F.total g) (r+t+r) (1/10^80) (buffer (F.total g) r X) := by
  have hp := weak_growth hg hi ht hs
  have hn := hx.exactCost.nonneg
  have he : Estimate (F.total g) t (1/10^84) (X-Y) := by
    apply hx.error.mono
    exact (mul_le_mul (by linarith only [hp] : Real.exp (t*(7000*g))-1 ≤ 1/10^90)
      ha hn (by norm_num)).trans (by norm_num)
  have hv : Estimate (F.total g) t (2*10^6) Y :=
    hx.bound.mono (mul_le_mul (by linarith only [hp]) ha hn (by norm_num))
  have hf := Estimate.free (F.total g) (show 0 ≤ r by linarith only [hr])
  obtain ⟨hl,hh⟩ := guard F hg hi hr hu i
  have hm := Estimate.insert (F.total g) (short (G.gate_proj i))
  have hm' := hf.times hm
  rw [add_zero] at hm'
  have hz := ((hf.times he).times hf).plus
    (((hl.times hv).times hf).plus ((hm'.times hv).times hh))
  have hq (K : Sq κ) :
      K * (X-Y) * K + (K * G.exc i * Y * K + K * G.gate i * Y * (G.exc i * K)) =
        K * X * K := by
    have hy' : G.gate i * (Y * (G.gate i * K)) = 0 := by
      rw [← Matrix.mul_assoc Y,← Matrix.mul_assoc,← Matrix.mul_assoc,hy,zero_mul]
    simp only [Fabric.exc,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,one_mul,hy',mul_zero]
    abel
  rw [hq] at hz
  exact hz.mono (by norm_num)

end Optic
end Mol
end Plaquette
