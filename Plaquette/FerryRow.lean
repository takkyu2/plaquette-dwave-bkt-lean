module

public import Plaquette.FerryAir
public import Plaquette.GrandUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two possible directions on a horizontal row. At least one avoids the seam for the whole prescribed length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

open Height
open Veil
variable {b : Bool} {i k : ℕ}

def place (y : Site n) (b : Bool) (i : ℕ) : Site n :=
  if b then y + Track.alongX i n else y - Track.alongX i n

@[simp] theorem place_zero (y : Site n) (b : Bool) : place y b 0 = y := by
  cases b <;> simp [place,Track.alongX,Prod.mk_zero_zero]

theorem place_dist (y : Site n) (b : Bool) (hi : 2*i ≤ n) :
    R (place y b i - y) = i := by
  have hh := Track.fill _ _ hi
  rw [sub_zero] at hh
  cases b
  · rw [reverse_dist]
    simp [place,hh]
  simp [place,hh]

theorem clear (h : y.1.val + 1 < side n) (i : Bool) : cross i ((y,false),false) = 0 := by
  unfold side at h
  cases i <;> simp [cross,coord]
  omega

def Room (y : Site n) (b : Bool) (d : ℕ) :=
  if b then y.1.val + d < side n else d ≤ y.1.val

theorem room (y : Site n) (h : 2*d ≤ n) : ∃ b, Room y b d := by
  by_cases hh : d ≤ y.1.val
  · exact ⟨false,hh⟩
  exact ⟨true,show y.1.val + d < side n by unfold side;omega⟩

theorem step_along (h : Room y b d) (hi : i < d) :
    ∃ (e : Bond n) (c : ℤ), Step (place y b i) (place y b (i+1)) e c ∧
      (e.1 = place y b i ∨ e.1 = place y b (i+1)) := by
  have he : Track.alongX (i+1) n = Track.alongX i n + step false := by
    simp [Track.alongX,step]
  cases b
  · change d ≤ y.1.val at h
    let u := place y false (i+1)
    have ht : tip (u,false) = place y false i := by
      simp only [u,tip,place,Bool.false_eq_true,ite_false,he,← sub_sub,sub_add_cancel]
    have hu : u.1.val + 1 < side n := by
      have hl := ZMod.val_lt y.1
      have hu : u.1 = ↑(y.1.val-(i+1)) := by
        rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val];rfl
      rw [hu,ZMod.val_natCast_of_lt (by omega)]
      omega
    refine ⟨(u,false),-1,⟨by simp,fun v => ?_,clear hu⟩,Or.inr rfl⟩
    rw [ht]
    simp [u,ray]
  change y.1.val + d < side n at h
  let u := place y true i
  have ht : tip (u,false) = place y true (i+1) := by
    simp [tip,u,place,he,add_assoc]
  have hu : u.1.val + 1 < side n := by
    have hu : u.1 = ↑(y.1.val+i) := by rw [Nat.cast_add,ZMod.natCast_zmod_val];rfl
    rw [hu,ZMod.val_natCast_of_lt (by omega)]
    omega
  refine ⟨(u,false),1,⟨by simp,fun v => ?_,clear hu⟩,Or.inl rfl⟩
  rw [ht,mul_one]

end Ferry
end Plaquette
