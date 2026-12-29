module

public import Plaquette.OpticEdge
public import Plaquette.DimerFlash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Normalized charge-resolved sum at the left edges, prior to averaging within a bin. -/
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

def edgeSignal (H : Sq κ) (x : Grid n d) (q : Bool) (δ : ℝ) (i j : Fin m) :=
  ∑ k, polarity q • edgePair H (A.strand x q k) δ i j

def edgeMean (H : Sq κ) (x : Grid n d) (q : Bool) (m : ℕ) (δ : ℝ) :=
  blend A.l δ (A.edgeSignal H x q δ (m:=m))

variable [Nonempty κ] (F : A.net.Transfer)

theorem edge_cost (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23) (hm : Optic.Mesh m δ)
    (x : Grid n d) (q : Bool) :
    Estimate (F.total g) (r+Optic.length m δ+r) (1/10^57)
      (buffer (F.total g) r (A.edgeMean (F.total g) x q m δ -
        buffer (F.total g) (Optic.length m δ/2) (A.lever x q))) := by
  let H := F.total g
  have he (i j : Fin m) (h : i < j) :
      Estimate H (r+Optic.length m δ+r) (1/10^78)
      (buffer H r (A.edgeSignal H x q δ i j) - (16 * shape A.l (sep δ i j)) •
        buffer H r (buffer H (Optic.length m δ/2) (A.lever x q))) := by
    have hh := Estimate.many (d:=univ) (fun k _ =>
      A.stripe_cost F hg hi hr hu (sep_nn hm.fine.le h) (before_nn hm.fine.le i)
        (after_nn hm.fine.le j) (by rw [span_time,hm.span_eq];norm_num) x q k)
    have hv : ∀ (s : ℝ) (f : Bool → Sq κ),
        (∑ i, buffer H s (f i)) = buffer H s (∑ i, f i) := by
      intros;rw [buffer,Finset.mul_sum,Finset.sum_mul];rfl
    simp only [span_time,← show H = F.total g from rfl,hv,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_bool,two_nsmul] at hh
    simp only [edgeSignal,edgePair,buffer,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.sub_mul,← add_smul,show ∀ z : ℝ, 8*z+8*z=16*z by intro;ring] at hh ⊢
    exact hh.mono (by norm_num)
  have hh := blend_error A.l hm (by norm_num) he
  rw [blend_buffer] at hh
  rw [edgeMean,buffer,Matrix.mul_sub,Matrix.sub_mul]
  exact hh.mono (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
