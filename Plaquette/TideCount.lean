module

public import Plaquette.TideBrief
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Choosing the number of blocks by the ratio of inverse temperature to volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

structure Count (V b : ℝ) (R : ℕ) : Prop where
  pos : 0 < R
  enough : 10^12 * b ≤ V*R
  short : V*R ≤ 2*10^12 * b ∨ R = 1
  many : 10^28 * R ≤ b

theorem count_exists (hv : 10^50 ≤ V) (hb : 10^28 ≤ b) : ∃ R, Count V b R := by
  have hp : 0 < V := by linarith only [hv]
  have hq : 0 < b := by linarith only [hb]
  let R := ⌈10^12 * b / V⌉₊
  have he : 10^12*b ≤ V*R := by
    rw [mul_comm V,← div_le_iff₀ hp]; exact Nat.le_ceil _
  have hs : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hr : V*R ≤ 2*10^12*b ∨ R = 1 := by
    by_cases ht : R = 1
    · exact Or.inr ht
    have hm : (2:ℝ) ≤ R := by exact_mod_cast (by omega : 2 ≤ R)
    have hu : (R:ℝ) < 10^12 * b / V + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hu)
    exact Or.inl (by linarith only [hx,mul_le_mul_of_nonneg_right hm hp.le])
  refine ⟨R,hs,he,hr,?_⟩
  rcases hr with hr|ht
  · linarith only [hr,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) R),
      Nat.cast_nonneg (α:=ℝ) R]
  simpa [ht] using hb

theorem Count.raw (h : Count V (β*g^2) R) (hu : 0 < u) :
    let x := β/(160*R*u)
    6*10^25 ≤ x*u*g^2 ∧ x*u*g^2 ≤ V/(16*10^13) ∧
      (V ≤ (32*10^13)*(x*u*g^2) ∨ R = 1) := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.pos
  let x := β/(160*R*u)
  have hx : 160*(x*u*g^2)*R = β*g^2 := by dsimp [x]; field_simp
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hr
    change 6*(10:ℝ)^25 * R ≤ x*u*g^2 * R
    linarith only [hx,h.many,hr]
  · apply le_of_mul_le_mul_right _ hr
    change x*u*g^2 * R ≤ V/(16*10^13) * R
    linarith only [hx,h.enough]
  rcases h.short with he|he
  · left
    apply le_of_mul_le_mul_right _ hr
    change V*R ≤ (32*10^13)*(x*u*g^2)*R
    linarith only [hx,he]
  exact Or.inr he

end Tide
end Surface
end Plaquette
