module

public import Plaquette.OrchardCross
public import Plaquette.LoamLocal
public import Plaquette.WireLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Size of all labels possibly changing a scalar factor near a pair of sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Canopy
open Loam Background Polymer.Orchard

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


variable {X₀ Y₀ : Bool → Site n} {m i l : ℕ} {u w : Label n → ℂ}


def reach0 (j : ℕ) := reachFactor*spanR j
def patchSize (j : ℕ) := reach0 j + spanR j
def capacity (j : ℕ) := 2 * 2^Loam.area (patchSize j)

def cluster (j : ℕ) (X₀ : Bool → Site n) :=
  (labels n j).filter (fun X => tiles j X ≤ 1 ∧ ∃ i, Near X (reach0 j) (X₀ i))

theorem inside (ht : tiles j X ≤ 1) (ho : Near X d o) :
    X ⊆ square o (d+spanR j) := by
  obtain ⟨x,hx,hr⟩ := ho
  intro y hy
  rw [mem_square,reverse_dist]
  refine (chain_dist o x y).trans (Nat.add_le_add hr ?_)
  rw [reverse_dist]
  exact (small_of_tiles ht hx).localFit y hy

theorem cluster_le (j : ℕ) (X₀ : Bool → Site n) :
    (cluster j X₀).card ≤ capacity j := by
  let A (o : Site n) := (square o (patchSize j)).powerset
  have h (o : Site n) : (A o).card ≤ 2^Loam.area (patchSize j) := by
    unfold A
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (area_le ..)
  have hl : cluster j X₀ ⊆ A (X₀ false) ∪ A (X₀ true) := by
    intro X hx
    obtain ⟨_,ht,i,hi⟩ := mem_filter.mp hx
    have hv : X ∈ A (X₀ i) := mem_powerset.mpr (inside ht hi)
    cases i
    · exact mem_union_left _ hv
    · exact mem_union_right _ hv
  rw [capacity,two_mul]
  exact (card_le_card hl).trans ((card_union_le ..).trans (Nat.add_le_add (h _) (h _)))

def shiftDist (j k : ℕ) := spanR j + apart k
def nextCap (j k : ℕ) := 2^Loam.area (shiftDist j k+spanR j)

def edges (n j k : ℕ) := edgeGas j k (id : Label n → Label n)

theorem walk (hx : X ∈ labels n j) (ht : tiles j X ≤ 1) (ho : Near X d o)
    (hy : Y ∈ hood (edges n j k) (labels n j) X) :
    Y ∈ labels n j ∧ tiles j Y ≤ 1 ∧ Near Y (d+shiftDist j k) o := by
  obtain ⟨hy,hg⟩ := mem_hood.mp hy
  have hty : tiles j Y ≤ 1 := hg.elim (fun e => e ▸ ht) (fun h => h.2.1)
  refine ⟨hy,hty,?_⟩
  have h : ¬Far (apart k) X Y := (band_iff (mem_labels.mp hx).1).mp (thin_edge hg)
  by_contra he
  apply h
  intro x h1 y h2
  apply lt_of_not_ge
  intro h3
  apply he
  refine ⟨y,h2,(chain_dist o x y).trans ?_⟩
  rw [shiftDist,← add_assoc]
  exact Nat.add_le_add (by rw [reverse_dist]; exact mem_square.mp (inside ht ho h1)) h3

theorem hood_le (hx : X ∈ labels n j) (ht : tiles j X ≤ 1) (k : ℕ) :
    (hood (edges n j k) (labels n j) X).card ≤ nextCap j k := by
  obtain ⟨o,ho⟩ := (mem_labels.mp hx).1
  have hp : Near X 0 o := ⟨o,ho,by simp [R_zero]⟩
  have he : hood (edges n j k) (labels n j) X ⊆
      (square o (shiftDist j k+spanR j)).powerset := by
    intro Y hy
    obtain ⟨_,h₁,h₂⟩ := walk hx ht hp hy
    rw [zero_add] at h₂
    exact mem_powerset.mpr (inside h₁ h₂)
  refine (card_le_card he).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (area_le ..)

end Canopy
end Coarse
end Plaquette
