module

public import Plaquette.BinCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! A contact bound polynomial in the fixed number of bins and independent of the number of blocks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

variable [Nonempty κ] (H : Sq κ)

def support (u : Fin N) : Tick N m → ℝ := mark u (fun _ => 4)

theorem cost (hm : Mol.Optic.Mesh m δ) (ht : 80*N ≤ β/Mol.Optic.unit m δ)
    (u : Fin N) (F : Fin 4 → Tick N m → Sq κ)
    (hf : ∀ i z, Estimate H 0 (support u z) (F i z)) (l : List (Tick N m)) :
    Envelope H (l.map (durationAt β δ)).sum (fun _ => (l.map (support u)).sum)
      (jets (run H β δ) Fin.val F l) := by
  induction l with
  | nil => simpa only [jets,List.map_nil,List.sum_nil] using (origin_bound (ι:=Fin 4) H)
  | cons z l ih =>
    have hp : 0 ≤ (l.map (support u)).sum := by
      refine List.sum_nonneg fun a ha => ?_
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact (hf 0 j).nonneg
    have hv := ih.block (fun _ => hp) Fin.val (q:=fun _ => support u z)
      (fun i => hf i z) (duration_nn hm ht z)
    simp only [List.map_cons,List.sum_cons,jets]
    simpa only [add_comm (support u z),run] using! hv

open scoped Matrix.Norms.L2Operator
theorem tag_norm (u : Fin N) (w : Fin m → ℝ) (A : Bool → Sq κ)
    (hw : ∀ i, |w i| ≤ 1) (ha : ∀ b, ‖A b‖ ≤ 4) (b : Bool) (z : Tick N m) :
    Estimate H 0 (support u z) (tag u w A b z) := by
  apply Estimate.insert
  rw [tag,norm_smul,Real.norm_eq_abs,support]
  rcases z with _|⟨v,i⟩
  · simp [mark]
  by_cases he : v=u
  · subst v;rw [on_slot,on_slot]
    exact (mul_le_mul (hw i) (ha b) (norm_nonneg _) zero_le_one).trans (by norm_num)
  simp [mark,he]

theorem contact (hh : H.IsSymm) (hm : Mol.Optic.Mesh m δ) (ht : 80*N ≤ β/Mol.Optic.unit m δ)
    (u : Fin N) (w t : Fin m → ℝ) (A B : Bool → Sq κ)
    (hw : ∀ i, |w i| ≤ 1) (hs : ∀ i, |t i| ≤ 1) (ha : ∀ b, ‖A b‖ ≤ 4) (hb : ∀ b, ‖B b‖ ≤ 4) :
    |quartet (run H β δ) (circle N m) (tag u w A) (tag u t B) / partition H β| ≤
      ((m:ℝ)*4)^4 := by
  have hf : ∀ i z, Estimate H 0 (support u z) (four (tag u w A) (tag u t B) i z) := by
    intro i z
    fin_cases i
    · exact tag_norm H u w A hw ha false z
    · exact tag_norm H u w A hw ha true z
    · exact tag_norm H u t B hs hb false z
    exact tag_norm H u t B hs hb true z
  have he := cost H hm ht u _ hf (circle N m) univ
  rw [total_duration N β hm,prod_const,card_univ,Fintype.card_fin,support,mark_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.trace_ratio hh

end Bins
end Surface
end Plaquette
