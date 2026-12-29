module

public import Plaquette.BinReal
public import Plaquette.DimerLocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Identify all separated-block kernel readings of the actual array. -/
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


open Time Optic Surface.Bins
variable {g β δ : ℝ} {m M : ℕ}

def readings (H : Sq κ) (β δ : ℝ) (m M : ℕ) : Light.Readings n d M :=
  fun u v x y => reading A.l H β δ m u v (A.strand x) (A.strand y)

variable [Nonempty κ] {H : Sq κ}

theorem photo_shot (H : Sq κ) (m : ℕ) (δ : ℝ) (x : Grid n d) :
    photo A.l H m δ (A.strand x) = A.pairShot H m δ x := photo_eq ..

theorem read_pair (h : H.IsSymm) (β : ℝ) (hm : Optic.Mesh m δ)
    (u v : Fin M) (hu : u ≠ v) (x y : Grid n d) :
    A.readings H β δ m M u v x y =
      Time.pair (Optic.unit m δ • H) (β/Optic.unit m δ) (Surface.lag u v)
        (A.exposure H m δ x) (A.exposure H m δ y) := by
  have he (x) : (A.exposure H m δ x)ᵀ = A.exposure H m δ x := by
    rw [exposure,centered_tr h,(A.pairShot_tr h m δ x).eq]
  rcases lt_or_gt_of_ne hu with ht|ht
  · rw [readings,early _ _ _ _ _ _ _ ht,A.photo_shot,A.photo_shot,around_center _ _ _ _ _ hm,
      Surface.lag_order ht];rfl
  rw [readings,Surface.Bins.swap _ _ _ _ _ _ _ ht,early _ _ _ _ _ _ _ ht,
    A.photo_shot,A.photo_shot,around_center _ _ _ _ _ hm,Surface.lag_swap,Surface.lag_order ht,
    Time.pair_symm (h.smul _) (he x) (he y)];rfl

theorem read_form (h : H.IsSymm) (β : ℝ) (hm : Optic.Mesh m δ)
    (u v : Fin M) (hu : u ≠ v) (w : Grid n d → ℝ) :
    Time.pair (Optic.unit m δ • H) (β/Optic.unit m δ) (Surface.lag u v)
      (mix w (A.exposure H m δ)) (mix w (A.exposure H m δ)) =
      formOf (A.readings H β δ m M u v) w := by
  rw [mix_pair]
  simp only [formOf,A.read_pair h β hm u v hu]

end ArrayData

end Dimer
end Mol
end Plaquette
