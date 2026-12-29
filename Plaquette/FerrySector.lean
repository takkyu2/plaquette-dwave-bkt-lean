module

public import Plaquette.FerryLine
public import Plaquette.FerrySplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A seam-free step reindexes the entire infinite current sector. All series are absolutely convergent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

open Veil

structure Step (y z : Site n) (e : Bond n) (c : ℤ) : Prop where
  unit : |c| = 1
  edge : ∀ v, ray e.1 (tip e) v * c = ray y z v
  seam : ∀ i, cross i (e,false) = 0

theorem Step.member (h : Step y z e c) :
    Height.Member x z w (u + Pi.single e c) ↔ Height.Member x y w u := by
  have he : dir (Pi.single e c) = 0 := by
    funext i
    simp [dir,winding,Pi.single_apply,h.seam]
  have hs : Height.net (Height.realJ (u + Pi.single e c)) =
      Height.net (Height.realJ u) + Height.source y z := by
    funext t
    rw [Pi.add_apply,net_eq,net_eq,balance_add,balance_one,h.edge,source_eq,Int.cast_add]
  have hs' : Height.source x z = Height.source x y + Height.source y z := by
    rw [Height.source,Height.source,Height.source,sub_add_sub_cancel]
  rw [Height.Member,Height.Member,dir_add,he,add_zero,hs,hs',add_left_inj]

def Step.iso (h : Step y z e c) (x : Site n) (w : Winding) :
    Height.Sector x y w ≃ Height.Sector x z w :=
  (Equiv.addRight (Pi.single e c : Current n)).subtypeEquiv
    (fun u => (Step.member (x:=x) (w:=w) (u:=u) h).symm)

theorem sum_all (ha : Big a) (hf : Seed.Coat.budget a F) (x y : Site n) (w : Winding)
    (D : Finset (Part n)) :
    Summable (fun j : Height.Sector x y w => ∑ A ∈ D, value a F A j.val) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert A D h ih => simp only [sum_insert h];exact (hf.value_sum ha x y w A).add ih

theorem Step.difference (h : Step y z e c) (ha : Big a) (hf : Seed.Coat.budget a F)
    (x : Site n) (w : Winding) :
    exactSum a (move a (tap a) e c F) x z w - exactSum a (move a 0 e c F) x z w =
      tap a * exactSum a F x y w := by
  have h₁ := kept (e:=e) ha h.unit (Set.right_mem_Icc.mpr (tap_pos ha).le) hf
  have h₂ := kept (e:=e) ha h.unit (Set.left_mem_Icc.mpr (tap_pos ha).le) hf
  rw [exactSum,exactSum,exactSum,← (sum_all ha h₁ x z w _).tsum_sub (sum_all ha h₂ x z w _),
    ← (h.iso x w).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun u => split_sum a (tap a) e c F u.val

end Ferry
end Plaquette
