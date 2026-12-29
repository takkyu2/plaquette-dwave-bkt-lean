module

public import Plaquette.FrostBlock
public import Plaquette.WatchLabel
public import Plaquette.TideAbsolute
import Mathlib.Tactic.NormNum

/-! Absolute cost of two single-bin marks, independent of the mesh size. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Time
abbrev Expanded (K m : ℕ) := Fin K × Bool × Bool × Fin m × Fin m
def ribbon (a : Fin K → Fin N) (v : X → Station ι) (i : X × Expanded K m) :=
  single (a i.2.1) i.2.2.2.2.1 i.2.2.2.2.2 (lamp (v i.1) i.2.2.1 i.2.2.2.1)

def LightTag (H : Sq κ) (F : Tick N m → Sq κ) :=
  ∃ r : Tick N m → ℝ, ((circle N m).map r).sum = 4 ∧ ∀ z, Estimate H 0 (r z) (F z)

theorem blip_tag [Nonempty κ] (H : Sq κ) (u : Fin N) (i : Fin m) {A : Sq κ} (ha : ‖A‖ ≤ 4) :
    LightTag H (blip u i A) := by
  refine ⟨Bins.mark u (fun j => if j = i then 4 else 0),?_,?_⟩
  · simp [mark_sum]
  intro z
  apply Estimate.insert
  cases z with
  | none => simp [blip,Bins.mark]
  | some p =>
    rcases p with ⟨v,j⟩
    by_cases h : v = u
    · subst v
      by_cases he : j = i <;> simp [blip,Bins.mark,he,ha]
    simp [blip,Bins.mark,h]

theorem ribbon_tag (S : Solid n) (hd : 0 < d) (H : Op (Sites n d)) (a : Fin K → Fin N)
    (i : Grid n d × Expanded K m) (b : Bool) :
    LightTag H (ribbon a stage i b) := by
  rw [ribbon,lamp_stage S hd]
  cases b <;> exact blip_tag H _ _ ((S.data hd).strand_cost ..)

theorem absolute (S : Solid n) (hd : 0 < d) (H : Op (Sites n d)) (hh : H.IsSymm)
    (hz : 0 < partition H β) (w : Window N m δ β) (a : Fin K → Fin N) :
    Canopy.Absolute (Bins.run H β δ) (circle N m) (ribbon a stage) (4^2) (partition H β) := by
  apply Tide.absolute hz
  intro Y _ _ u o
  have hf (i : Y) := ribbon_tag S hd H a (u i).1 (u i).2
  unfold LightTag at hf
  choose r hr hf using hf
  have ht := (tags H w o hf (circle N m) univ).trace hh
  simpa only [hr,prod_const,card_univ,total_duration N β w.mesh] using! ht

end Mol.Dimer.Fold.Frost
end Plaquette
