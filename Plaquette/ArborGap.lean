module

public import Plaquette.ArborPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unused corridor controls periodic distances as well as distances inside the box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

open Height Seed
variable {d : ℕ} {i j : Index d n} {p q : Coord n}

theorem point_gap (hp : p.val+2002 < q.val) (hq : q.val+2002 < side n) :
    2002 < rad (p-q) := by
  have he : q-p = (↑(q.val-p.val):Coord n) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← rad_neg,neg_sub,he,rad,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem axis_gap (he : e ∈ part i) (hf : f ∈ part j) {b : Bool}
    (hb : (row i b).val < (row j b).val) : 2002 < R (e.1 - f.1) := by
  have hl : foot (row i b)+spacing d ≤ foot (row j b) := by
    unfold foot
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hb
  have hp := foot_fits (row j b)
  have hv := footprint he b
  have hw := footprint hf b
  unfold spacing at hl hp
  refine lt_of_lt_of_le ?_ (R_low b _)
  rw [show coord b (e.1-f.1) = coord b e.1 - coord b f.1 by cases b <;> rfl]
  exact point_gap (by omega) (by omega)

theorem gap (he : e ∈ part i) (hf : f ∈ part j) (h : i ≠ j) :
    2002 < R (e.1-f.1) := by
  have hh : ∃ b, (row i b).val ≠ (row j b).val := by
    by_contra! hn
    exact h (Prod.ext (Fin.ext (hn false)) (Fin.ext (hn true)))
  obtain ⟨b,hb⟩ := hh
  rcases lt_or_gt_of_ne hb with hl|hr
  · exact axis_gap he hf hl
  rw [reverse_dist]
  exact axis_gap hf he hr

theorem spaced (n d : ℕ) : Spaced (part (d:=d) (n:=n)) := by
  intro i j h e he f hf ht
  have hx := gap he hf h
  rcases ht with ht|hh
  · have hu := seats_close (head_seat e) (show f.1 ∈ seats e by rw [ht];exact head_seat _)
    omega
  apply hh
  intro x h₁ y h₂
  have hv := seats_close (head_seat e) h₁
  have hw := seats_close h₂ (head_seat f)
  have h₃ := chain_dist e.1 x f.1
  have h₄ := chain_dist x y f.1
  change 2000 < R (x-y)
  omega

end Arbor
end Plaquette
