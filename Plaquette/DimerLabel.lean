module

public import Plaquette.DimerExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Replace a full time-averaged electronic pair by the bare spin with a time buffer on both sides. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Time Optic
variable [Nonempty κ] (F : A.net.Transfer) {g δ r : ℝ} {m : ℕ}

theorem shot_replace (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23) (hm : Optic.Mesh m δ) (x : Grid n d) (q : Bool) :
    Estimate (F.total g) (r+Optic.length m δ+r) (1/10^56)
      (buffer (F.total g) r (A.shot (F.total g) x q m δ -
        buffer (F.total g) (Optic.length m δ/2) (A.lever x q))) := by
  have hf := Estimate.free (F.total g) (show 0 ≤ r by linarith only [hr])
  have hv := (hf.times (A.shot_move F hg (hi.trans (by norm_num)) hm x q)).times hf
  have hh := hv.plus (A.edge_cost F hg hi hr hu hm x q)
  simp only [buffer,← Matrix.add_mul,← Matrix.mul_add,sub_add_sub_cancel] at hh
  exact hh.mono (by norm_num)

theorem pairShot_replace (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23) (hm : Optic.Mesh m δ) (x : Grid n d) :
    Estimate (F.total g) (r+Optic.length m δ+r) (1/10^55)
      (buffer (F.total g) r (A.pairShot (F.total g) m δ x -
        buffer (F.total g) (Optic.length m δ/2) (A.east x))) := by
  have hh := Estimate.many (d:=univ) fun q _ => A.shot_replace F hg hi hr hu hm x q
  have hs (s : ℝ) (Y : Bool → Sq κ) :
      ∑ q, buffer (F.total g) s (Y q) = buffer (F.total g) s (∑ q, Y q) := by
    simp only [buffer,Finset.mul_sum,Finset.sum_mul]
  simp only [hs,sum_sub_distrib,A.lever_sum] at hh
  exact hh.mono (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
