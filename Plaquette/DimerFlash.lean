module

public import Plaquette.DimerStem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Combine the two species, including both distinct-molecule cross terms. -/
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
variable [Nonempty κ] (F : A.net.Transfer) {g a b t r : ℝ}

theorem stripe_cost (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+t+b ≤ 10^23)
    (x : Grid n d) (q k : Bool) :
    Estimate (F.total g) (r+(a+t+b)+r) (1/10^79)
      (buffer (F.total g) r
        (polarity q • Optic.stripe (F.total g) a t b (A.strand x q k) (A.strand x q k) -
          buffer (F.total g) ((a+t+b)/2) ((8 * shape A.l t) • A.lever x q))) := by
  have he := (Estimate.many (d:=univ) (fun i : Bool => fun _ =>
    Estimate.many (d:=univ) fun j : Bool => fun _ =>
      Optic.stripe_cost F hg hi hr hu ht ha hb hs (x,i) (x,j) q k)).smul (polarity q)
  have hv : ∀ (s : ℝ) (f : Bool → Sq κ),
      (∑ i, buffer (F.total g) s (f i)) = buffer (F.total g) s (∑ i, f i) := by
    intros;rw [buffer,Finset.mul_sum,Finset.sum_mul];rfl
  have hp : |polarity q| = 1 := by cases q <;> norm_num [polarity]
  have hm : polarity q * polarity q = 1 := by cases q <;> norm_num [polarity]
  simp only [hp,hv,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,
    stamp_sum] at he
  rw [show A.net.site = A.M by rfl,A.stripe_sum] at he
  simp only [buffer,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,smul_sub,
    smul_smul,← mul_assoc,hm,one_mul] at he ⊢
  exact he.mono (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
