module

public import Plaquette.WatchPlaced
public import Plaquette.OctetPrice
public import Plaquette.MixSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! A budget per slot for arbitrarily supported insertions in the eight-label trace. -/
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

def TagBound (H : Sq κ) (F : Tick N m → Sq κ) :=
  ∃ r : Tick N m → ℝ, ((circle N m).map r).sum = 4*m ∧ ∀ z, Estimate H 0 (r z) (F z)

variable [Nonempty κ] (H : Sq κ)

omit [Nonempty κ] in
theorem TagBound.sign {F : Tick N m → Sq κ} (hf : TagBound H F) {r : ℝ} (hr : r*r = 1) :
    TagBound H (fun z => r • F z) := by
  obtain ⟨c,hc,he⟩ := hf
  refine ⟨c,hc,fun z => ?_⟩
  have hh : |r| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hr,Real.sqrt_one]
  simpa only [hh,one_mul] using (he z).smul r

variable [Fintype I] [DecidableEq I]
theorem tags (w : Window N m δ β) (o : I → ℕ)
    {F : I → Tick N m → Sq κ} {r : I → Tick N m → ℝ}
    (hf : ∀ i z, Estimate H 0 (r i z) (F i z)) (l : List (Tick N m)) :
    Envelope H (l.map (durationAt β δ)).sum (fun i => (l.map (r i)).sum)
      (jets (run H β δ) o F l) := by
  induction l with
  | nil => simpa only [jets,List.map_nil,List.sum_nil] using (origin_bound (ι:=I) H)
  | cons z l ih =>
    have hp (i : I) : 0 ≤ (l.map (r i)).sum := by
      refine List.sum_nonneg fun t ht => ?_
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact (hf i j).nonneg
    have ht := ih.block hp o (fun i => hf i z) (duration_nn w.mesh w.le z)
    simp only [List.map_cons,List.sum_cons,jets]
    simpa only [add_comm (r _ z),Bins.run] using! ht

theorem tags_trace (w : Window N m δ β) (hH : H.IsSymm) (o : I → ℕ)
    {F : I → Tick N m → Sq κ} (hf : ∀ i, TagBound H (F i)) :
    |(jets (run H β δ) o F (circle N m) univ).trace| ≤
      (4*(m:ℝ))^Fintype.card I * Time.partition H β := by
  unfold TagBound at hf
  choose r hr hf using hf
  have ht := (tags H w o hf (circle N m) univ).trace hH
  simpa only [hr,prod_const,card_univ,total_duration N β w.mesh] using ht

variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (hd : 0 < d)
include hd

theorem unit_tag (H : Op (Sites n d)) (i : Label (Grid n d) N m) (q : Bool) :
    TagBound H (ink S.l δ stage i q) := by
  refine ⟨Bins.support i.2.1,?_,?_⟩
  · rw [Bins.support,mark_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,mul_comm]
  rw [ink,lamp_stage S hd]
  exact Bins.tag_norm H _ _ _ (vec_small _ _ _ _) ((S.data hd).strand_cost _ _ _) _

theorem side_tag (H : Op (Sites n d)) (s : Bool) (i : Label (Half a d) N m) (q : Bool) :
    TagBound H (fun z => (foldMap a b).push
      (onSide (Mirror.parity (Strip a d)) s (ink S.l δ (desk a) i) q z)) := by
  have hm := multiplier_sq (tint_sq a i.1) s i.2.2.1
  have hh := TagBound.sign H (unit_tag S hd H (twirl (cells a b) s i) q (δ:=δ)) hm
  have he := send_ink a b S.l δ s i q
  simp only [he,smul_smul,hm,one_smul] at hh
  exact hh

end Fold


end Dimer
end Mol
end Plaquette
