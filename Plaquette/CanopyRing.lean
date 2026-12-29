module

public import Plaquette.Canopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Propagation of the one-site agreement through a fixed number of contact layers. -/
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


def localPair (j : ℕ) (x y : Site n) (u w : Label n → ℂ) :=
  ∀ X ∈ labels n j, tiles j X ≤ 1 → ¬Near X (reach0 j) x →
    ¬Near X (reach0 j) y → u X = w X

theorem localPair.swap (hu : localPair j x y u w) : localPair j y x u w :=
  fun X hx ht hn hp => hu X hx ht hp hn

theorem centered (s h : ℝ) (j k : ℕ) (v : State n) (G : Batch n)
    (x y : Site n) (l : Winding) :
    localPair j x y (((wireData x y l).tilted s h j k v G).cash j)
      ((Background.reference j k v).cash j) := by
  intro X _ _ ha hb
  apply tilted_cash
  intro a ha' b hb'
  change b ∈ faultsOf x y at hb'
  unfold faultsOf at hb'
  split at hb'
  · simp at hb'
  rcases mem_insert.mp hb' with rfl|hb'
  · exact lt_of_not_ge (fun h => ha ⟨a,ha',by rw [reverse_dist]; exact h⟩)
  obtain rfl := mem_singleton.mp hb'
  exact lt_of_not_ge (fun h => hb ⟨a,ha',by rw [reverse_dist]; exact h⟩)

def close (j : ℕ) (o : Site n) (δ : ℝ) (u w : Label n → ℂ) :=
  ∀ X ∈ labels n j, X ⊆ square o (patchSize j) → ‖u X-w X‖ ≤ δ

theorem at_patch {E : Background n} {F : Batch n}
    (c : Budget s h j k (D.tilted s h j k v G))
    (p : Patch s h t ε j k D E o (patchSize j))
    (he : 0 ≤ ε) (hh : 0 ≤ h) (hj : j ≤ k) (hm : 1 ≤ M)
    (hG : Nearby s h t ε j G F o (patchSize j) M) :
    close j o (ε*M) ((D.tilted s h j k v G).cash j)
      ((E.tilted s h j k v F).cash j) :=
  fun X hx hs => (coins c p he hh hj hm hx hs (hG X hx hs)).gap

def limitDist (j k m : ℕ) := patchSize j + m*shiftDist j k + reach0 j
def distant (d : ℕ) (X₀ Y₀ : Bool → Site n) := ∀ a b, d < R (X₀ a-Y₀ b)

theorem distant.swap (h : distant d X₀ Y₀) : distant d Y₀ X₀ := by
  intro a b
  rw [reverse_dist]
  exact h b a

theorem alone (ht : tiles j X ≤ 1) (ho : Near X d o)
    (hl : d+spanR j+reach0 j < R (o-y)) : ¬Near X (reach0 j) y := by
  rintro ⟨z,hz,he⟩
  apply hl.not_ge
  refine (chain_dist o z y).trans (Nat.add_le_add ?_ ?_)
  · rw [reverse_dist]
    exact mem_square.mp (inside ht ho hz)
  rw [reverse_dist]
  exact he

end Canopy
end Coarse
end Plaquette
