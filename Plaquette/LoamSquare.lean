module

public import Plaquette.LoamCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The number of active slots seen by a bounded patch is independent of volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


def area (d : ℕ) := (2*d+1)^2
def count (d : ℕ) := 2^area d * (area d+1)

def relevant (j : ℕ) (o : Site n) (d : ℕ) :=
  (slots n j).filter (fun u => u.1 ⊆ square o d ∧ ∀ i, u.2 = some i → i ∈ u.1)

theorem area_le (o : Site n) (d : ℕ) : (square o d).card ≤ area d := by
  rw [square_card]
  exact ball_card n d

theorem count_le (j : ℕ) (o : Site n) (d : ℕ) : (relevant j o d).card ≤ count d := by
  let W := insert (none : Option (Site n)) ((square o d).image some)
  have hs : relevant j o d ⊆ (square o d).powerset ×ˢ W := by
    rintro ⟨X,i⟩ hi
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hi
    refine mem_product.mpr ⟨mem_powerset.mpr hu,?_⟩
    cases i with
    | none => exact mem_insert_self ..
    | some a => exact mem_insert_of_mem (mem_image.mpr ⟨a,hu (hv a rfl),rfl⟩)
  refine (card_le_card hs).trans ?_
  rw [card_product,card_powerset]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (area_le o d))
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (area_le o d)) _))

theorem absent {a : Slot n} (hx : a ∈ slots n j) (hr : X ⊆ square o d)
    (hv : place j a ⊆ X) (hn : a ∉ relevant j o (d+spanR j)) (z : Plan n) (k : ℕ) :
    basal z.source a = 0 ∧ z.output j k a = 0 ∧ basal (z.cash j) a = 0 := by
  have ht : a.1 ⊆ square o (d+spanR j) := by
    intro b hb
    obtain ⟨c,hc,hl⟩ := Background.recover_reach hx hv b hb
    exact mem_square.mpr ((chain_dist b c o).trans (by
      have := mem_square.mp (hr hc)
      omega))
  obtain ⟨A,_|r⟩ := a
  · exact (hn (mem_filter.mpr ⟨hx,ht,fun i hi => by cases hi⟩)).elim
  have hh : ¬valid j A r := by
    intro h
    exact hn (mem_filter.mpr ⟨hx,ht,fun i hi => by
      have : r = i := Option.some.inj hi
      exact this ▸ h.2⟩)
  simp [Plan.output,basal,retain,funded,hh]

theorem empty_cut (hr : X ⊆ square o d) (z : Plan n) (j k : ℕ) :
    zeroAway (slots n j) (relevant j o (d+spanR j)) (place j) X
      (basal z.source) (z.output j k) (basal (z.cash j)) :=
  fun _ hx hv hn => absent hx hr hv hn z k

end Loam
end Coarse
end Plaquette
