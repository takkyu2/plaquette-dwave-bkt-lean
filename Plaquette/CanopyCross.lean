module

public import Plaquette.CanopyWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Four finite shell factors with two independently movable endpoints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Canopy
open Harmonic Loam Background Polymer.Orchard

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


variable {X₀ Y₀ : Bool → Site n} {m i l : ℕ} {u w : Label n → ℂ}


variable {p : Bool → Bool → Plan n} {q : Plan n}

def rate (j k : ℕ) (q p : Plan n) := p.amount j k / q.amount j k

theorem unpack (j k : ℕ) (q p : Plan n) :
    rate j k q p = ratio (edges n j k) (labels n j) (q.cash j) (p.cash j) := by
  have eq (d : Plan n) : d.amount j k = gas (edges n j k) (d.cash j) (labels n j) := by
    have hc : ∀ x ∈ labels n j, ¬ small j id x → d.cash j x = 0 :=
      fun _ _ hh => ite_eq_right hh
    exact thin_gas hc (Subset.refl _) (mid k id)
  rw [rate,eq,eq,ratio]

theorem outside {a b : Bool}
    (hf : localPair j (X₀ a) (Y₀ b) (q.cash j) w) (hx : X ∈ labels n j)
    (hu : X ∉ cluster j X₀) (hv : X ∉ cluster j Y₀ \ cluster j X₀)
    (hw : ¬ tiles j X ≤ 1 → w X = 0) : q.cash j X = w X := by
  by_cases ht : tiles j X ≤ 1
  · refine hf X hx ht (fun hp => hu (mem_filter.mpr ⟨hx,ht,a,hp⟩)) ?_
    exact fun hp => hv (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,ht,b,hp⟩,hu⟩)
  rw [hw ht]
  exact ite_eq_right ht

def cycle (x : Bool → Bool → ℂ) := x false false * x true true - x false true * x true false

theorem cross (hq : Quiet j k (q.cash j)) (hp : ∀ a b, Quiet j k ((p a b).cash j))
    (hf : ∀ a b, localPair j (X₀ a) (Y₀ b) ((p a b).cash j) (q.cash j))
    (hr : ∀ a, close j (X₀ a) δ ((p a a).cash j) ((p a (!a)).cash j))
    (hc : ∀ b, close j (Y₀ b) δ ((p b b).cash j) ((p (!b) b).cash j))
    (hδ : 0 ≤ δ) (hs : distant (limitDist j k m) X₀ Y₀) :
    ‖cycle (fun a b => rate j k q (p a b))‖ ≤
      Orchard.bill (nextCap j k) δ m * crossPrice (capacity j) := by
  have hA : cluster j X₀ ⊆ labels n j := filter_subset ..
  have hB : cluster j Y₀ \ cluster j X₀ ⊆ labels n j \ cluster j X₀ :=
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)
  have fh (a b : Bool) (X : Label n) (hx : X ∈ labels n j)
      (hu : X ∉ cluster j X₀) (hv : X ∉ cluster j Y₀ \ cluster j X₀) :
      (p a b).cash j X = q.cash j X := outside (hf a b) hx hu hv (fun ht => ite_eq_right ht)
  simp only [cycle,unpack]
  refine (Orchard.cross (G:=edges n j k) hq (hp false false) (hp false true)
    (hp true false) (hp true true) hδ hA hB (cluster_le ..)
    ((card_le_card sdiff_subset).trans (cluster_le ..))
    (fh false false) (fh false true) (fh true false) (fh true true) ?_ ?_).gap
  · intro X hx
    exact ⟨rows (hf false false) (hf false true) hδ (hr false) hs hx,
      rows (hf true true) (hf true false) hδ (hr true) hs hx⟩
  intro X hx
  have hv := (mem_sdiff.mp hx).1
  exact ⟨rows (hf false false).swap (hf true false).swap hδ (hc false) hs.swap hv,
    rows (hf true true).swap (hf false true).swap hδ (hc true) hs.swap hv⟩

end Canopy
end Coarse
end Plaquette
