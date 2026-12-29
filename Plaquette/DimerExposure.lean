module

public import Plaquette.DimerBin
public import Plaquette.OpticPairFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Exact pair averaged within each time bin, retaining its two separated charge components. -/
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
variable {g δ r : ℝ} {m : ℕ}

def signal (H : Sq κ) (x : Grid n d) (q : Bool) (δ : ℝ) (i j : Fin m) :=
  ∑ k, polarity q • doubleBin H (A.strand x q k) δ i j

def shot (H : Sq κ) (x : Grid n d) (q : Bool) (m : ℕ) (δ : ℝ) :=
  blend A.l δ (A.signal H x q δ (m:=m))
def pairShot (H : Sq κ) (m : ℕ) (δ : ℝ) (x : Grid n d) :=
  ∑ q, A.shot H x q m δ

variable [Nonempty κ] {H : Sq κ}

theorem shot_tr (h : H.IsSymm) (x : Grid n d) (q : Bool) (m : ℕ) (δ : ℝ) :
    (A.shot H x q m δ)ᵀ = A.shot H x (!q) m δ := by
  have he (k) : (fun b => (A.strand x q k b)ᵀ) = A.strand x (!q) k := funext (A.strand_tr x q k)
  have hh : polarity (!q) = -polarity q := by cases q <;> norm_num [polarity]
  rw [shot,blend_tr,shot]
  congr 1
  funext i j
  simp only [signal,transpose_sum,transpose_smul,bin_tr h,he,smul_neg,hh,neg_smul]

theorem pairShot_tr (h : H.IsSymm) (m : ℕ) (δ : ℝ) (x : Grid n d) :
    (A.pairShot H m δ x).IsSymm := by
  rw [IsSymm,pairShot,Fintype.sum_bool,transpose_add,A.shot_tr h,A.shot_tr h,add_comm]
  rfl

theorem shot_cost (hm : Optic.Mesh m δ) (x : Grid n d) (q : Bool) :
    Estimate H (Optic.length m δ) (10^22) (A.shot H x q m δ) := by
  refine (blend_estimate A.l hm (a:=64) (by norm_num) ?_).mono (by norm_num)
  intro i j h
  have he (k : Bool) := (bin_cost (H:=H) hm.fine.le h _ (A.strand_cost x q k)).smul (polarity q)
  have hh := Estimate.many (d:=univ) (fun k _ => he k)
  exact hh.mono (by cases q <;> norm_num [polarity])

theorem pairShot_cost (hm : Optic.Mesh m δ) (x : Grid n d) :
    Estimate H (Optic.length m δ) (10^23) (A.pairShot H m δ x) :=
  (Estimate.many (d:=univ) fun q _ => A.shot_cost (H:=H) hm x q).mono (by norm_num)

variable (F : A.net.Transfer)

theorem shot_move (hg : 0 ≤ g) (hi : g ≤ 1) (hm : Optic.Mesh m δ) (x : Grid n d) (q : Bool) :
    Estimate (F.total g) (Optic.length m δ) (1/10^86)
      (A.shot (F.total g) x q m δ - A.edgeMean (F.total g) x q m δ) := by
  refine (blend_difference A.l hm (a:=1/10^106) (by norm_num) ?_).mono (by norm_num)
  intro i j h
  have he (k : Bool) := (bin_move hm.fine.le h _ (A.strand_cost x q k) (fun b _ hs hu =>
    A.strand_slip F hg hi hs (hu.trans hm.step) x q k b)).smul (polarity q)
  have hh := Estimate.many (d:=univ) (fun k _ => he k)
  simp only [smul_sub,sum_sub_distrib] at hh
  exact hh.mono (by cases q <;> norm_num [polarity])

end ArrayData

end Dimer
end Mol
end Plaquette
