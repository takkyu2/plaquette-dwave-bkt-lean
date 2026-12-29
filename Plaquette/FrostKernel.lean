module

public import Plaquette.FrostTransform

/-! Replacing a source within the full generating function. -/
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

open Crystal.Canopy (value Part)
open Time

theorem independent (l : Levels) (δ : ℝ) (f : Canopy.Field Part n d) (v : Part → ℝ)
    (j : Grid n d × Panel K m) :
    value v f (palette l δ K m) j = value v f (plain K) (j.1,j.2.2.1) *
      (mult l δ j.2.2.2.2 : ℂ) :=
  separate_value v f j.1 j.2 _ _ (fun b => palette_eq l δ b j.2)

def install (j : Fin K → Fin N) (i : X × Panel K m) : X × Panel N m :=
  (i.1,j i.2.1,i.2.2)

theorem physical (l : Levels) (δ : ℝ) (K m : ℕ) (p : Fin K → Fin N) (v : Part → ℝ)
    (f : Canopy.Field Part n d) (H : Tick N m → Op (Sites n d)) :
    Grove.series H (circle N m)
      (ink l δ stage ∘ install p) (value v f (palette l δ K m)) =
    Grove.series H (circle N m)
      (ribbon p stage) (value v f (expanded l δ K m)) := by
  apply Tide.change
  intro y hy
  have he (j : Grid n d × Expanded K m) :
      value v f (expanded l δ K m) j = value v f (plain K) (j.1,j.2.2.1) *
        (mass l δ j.2.2.2.2.1 j.2.2.2.2.2 : ℂ) :=
    separate_value v f j.1 j.2 _ _ (fun b => rfl)
  simp only [Tide.integralPair,Panel,Profile,Expanded,Fintype.sum_prod_type,independent,he]
  exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun k _ => trace_modes hy l δ (p u)
      (lamp (stage x) q k) (value v f (plain K) (x,q))

end Mol.Dimer.Fold.Frost
end Plaquette
