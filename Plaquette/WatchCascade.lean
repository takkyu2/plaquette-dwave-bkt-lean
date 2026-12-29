module

public import Plaquette.WatchOctet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Estimate the two-pair overlap by summing the octet estimate against the actual pencil labels. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open Crystal.Layer (plane lhs rhs Opposed cov face_match plane_step)
variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (h : Band n d g β) (w : Window N m δ β)
include h w


omit h in
theorem plane_mass (c : Bool) :
    (∑ i, |pencil (N:=N) (m:=m) S.l δ (plane a (lhs b c) ∘ cells a b false) i|) ≤
      4*(m:ℝ) := by
  let f := plane a (lhs b c) ∘ cells a b false
  have hp (v) : 0 ≤ f v := by
    simp only [f,Function.comp_apply,Layer.plane,Layer.sheetAt,Pi.smul_apply,smul_eq_mul]
    have hx := Flow.length_pos d
    split <;> positivity
  have ht := face_match a b c (fun _ => 1)
  simp only [mul_one] at ht
  have he : ∑ v, |f v| = 1 := by
    simp only [abs_of_nonneg (hp _),f,ht]
    cases c <;> simp [seamWeight,Fintype.sum_prod_type,Layer.weight_total]
  have hn := w.npos
  change (∑ i, |pencil (N:=N) (m:=m) S.l δ f i|) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [pencil,abs_mul,← Finset.mul_sum,← Finset.sum_mul,he,one_mul]
  rw [Fintype.sum_prod_type]
  simp only [abs_div,abs_of_pos hn,← Finset.sum_div,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [mul_div_cancel_left₀ _ hn.ne']
  exact slope_l1 S.l w.mesh

theorem cascade :
    ∀ᶠ j in atTop, size ((beam S a d g δ N m j false * beam S a d g δ N m j true)
      *ᵥ base S a b g β δ N m j) ≤ 2*(4*(m:ℝ))^12*Z S h.hd g β := by
  have hp := Z_pos S h.hd g β
  filter_upwards [two_rays S a b h w] with j hj
  have ha := beam_acts S a b h.pos w.mesh.fine β N m j false
  have hb := beam_acts S a b h.pos w.mesh.fine β N m j true
  unfold Acts at ha hb
  let u := pencil (N:=N) (m:=m) S.l δ (plane a (lhs b false) ∘ cells a b false)
  let v := pencil (N:=N) (m:=m) S.l δ (plane a (lhs b true) ∘ cells a b false)
  have hz : 0 ≤ 2*(4*(m:ℝ))^8*Z S h.hd g β := by positivity
  have he := combine_size (by positivity : 0 ≤ (∑ i, |v i|)^2*(2*(4*(m:ℝ))^8*Z S h.hd g β))
    (fun i => combine_size hz (hj i) v) u
  rw [← mulVec_mulVec,← hb.first,← ha.second]
  refine he.trans ?_
  have hu := pow_le_pow_left₀ (show 0 ≤ ∑ i, |u i| by positivity) (plane_mass S a b w false) 2
  have hv := pow_le_pow_left₀ (show 0 ≤ ∑ i, |v i| by positivity) (plane_mass S a b w true) 2
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (sq_nonneg _) (sq_nonneg _)) hz).trans_eq
    (by ring)

end Fold


end Dimer
end Mol
end Plaquette
