module

public import Plaquette.FarSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Embedding fixed lattice sites in large even boxes. Reflections are across bonds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

abbrev Space (n : ℕ) := Fin n → ℤ

def embed (d : ℕ) (x : Space n) : Grid n d := fun i => (x i : Cycle d)
def up (j : Fin n) (x : Space n) : Space n := fun i => if i = j then x i+1 else x i
def flip (a : Fin n) (b : ℤ) (x : Space n) : Space n :=
  fun i => if i = a then 2*b-1-x i else x i

theorem up_embed (d : ℕ) (j : Fin n) (x : Space n) :
    embed d (up j x) = step j (embed d x) := by
  funext i
  by_cases h : i = j <;> simp [embed,up,step,h]

theorem flip_flip (a : Fin n) (b : ℤ) (x : Space n) : flip a b (flip a b x) = x := by
  funext i
  by_cases h : i = a <;> simp [flip,h]

theorem flip_up (a j : Fin n) (b : ℤ) (x : Space n) :
    (if a = j then up j (flip a b (up j x)) = flip a b x
     else flip a b (up j x) = up j (flip a b x)) := by
  split
  · next he =>
      subst j
      funext i; by_cases h : i = a <;> simp [flip,up,h]; omega
  next he =>
    funext i
    by_cases h : i = a
    · subst i; simp [flip,up,he]
    simp [flip,up,h]

theorem cast_lt {x y : ℤ} (h : x < y) : ∀ᶠ d : ℕ in atTop,
    (x : Cycle d) ≠ (y : Cycle d) := by
  let r := (y-x).toNat
  have hr : (r:ℤ) = y-x := Int.toNat_of_nonneg (by omega)
  filter_upwards [eventually_ge_atTop r] with d hd
  intro he
  have hh : (r : Cycle d) = 0 := by
    rw [← Int.cast_natCast,hr,Int.cast_sub,he,sub_self]
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hv
  omega

theorem eventually_ne {x y : Space n} (h : x ≠ y) :
    ∀ᶠ d in atTop, embed d x ≠ embed d y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rcases lt_or_gt_of_ne hi with he|he
  · exact (cast_lt he).mono fun _ hh e => hh (congrFun e i)
  exact (cast_lt he).mono fun _ hh e => hh (congrFun e.symm i)

theorem eventually_injective {J : Type} [Finite J] {x : J → Space n}
    (h : Function.Injective x) :
    ∀ᶠ d in atTop, Function.Injective (fun i => embed d (x i)) := by
  have hh : ∀ᶠ d in atTop, ∀ i j, i ≠ j → embed d (x i) ≠ embed d (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact (eventually_ne (h.ne he)).mono fun _ ht _ => ht
  exact hh.mono fun _ he _ _ hab => Classical.byContradiction fun hn => he _ _ hn hab

end Far
end Crystal
end Plaquette
