module

public import Plaquette.AffineJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Combined two-scale estimates for the first and second differences of a small label. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

variable {o : Site n}

theorem AtScale.lower (h : AtScale X a r m f p) (hk : k ≤ m) : AtScale X a r k f p :=
  h.mono (Finset.Subset.refl _) le_rfl hk

theorem AtScale.put (h : AtScale {o} a r m f p) (ho : o ∈ X) (ha : a ≤ b) :
    AtScale X b r m f p :=
  h.mono (singleton_subset_iff.mpr ho) ha le_rfl

theorem AtScale.around (h : AtScale {o} a r m f p) (ha : a ≤ b) :
    AtScale {o} b r m f p :=
  h.mono (Finset.Subset.refl _) ha le_rfl

theorem AtScale.rescale (h : AtScale X a r 1 f p) (hr : 0 < r) (hs : r ≤ s) :
    AtScale X a s 1 f (r/s*p) := by simpa only [pow_one] using h.change hr hs

theorem AtScale.second (h : AtScale {o} a r 1 f p) (hr : 0 < r) (hs : r ≤ s)
    (ha : 4*a+8 < side n) :
    AtScale {o} (2*a+1) s 1 (f-primary o (dipole o f))
      ((r/s)^2*((1+(2*a+1)*r⁻¹)*p)) :=
  (((h.affine hr ha).2.change hr hs).lower (by decide))

theorem AtScale.leader (h : AtScale {o} a r 1 f p) (hr : 0 < r) (hs : r ≤ s)
    (ha : 4*a+8 < side n) :
    AtScale {o} 1 s 1 (primary o (dipole o f)) (r/s*p) :=
  (primary_cost _ _ _).raise
    ((mul_le_mul_of_nonneg_right (h.affine hr ha).1 (by have := hr.trans_le hs; positivity :
      0 ≤ s⁻¹)).trans_eq (by ring))

theorem AtScale.move (h : AtScale {o} a r 1 f p) (hr : 0 < r) (hs : r ≤ s)
    (ha : 4*a+8 < side n) :
    AtScale {o} (2*a+1) s 1 (f + primary o (dipole o f)) (2*(r/s*p)) := by
  rw [two_mul (r/s*p)]
  exact ((h.rescale hr hs).around (b:=2*a+1) (by omega)).add ((h.leader hr hs ha).around (b:=2*a+1) (by omega))

end Height
end Plaquette
