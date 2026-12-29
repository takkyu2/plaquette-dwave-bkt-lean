module

public import Plaquette.CanopyRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Graph agreement follows from a comparison at just the shared endpoint. -/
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


variable {a b c : Bool} {f : Label n → ℂ}

theorem across (hu : localPair j (X₀ a) (Y₀ b) u f)
    (hw : localPair j (X₀ a) (Y₀ (!b)) w f) (hδ : 0 ≤ δ)
    (hl : close j (X₀ a) δ u w) (hx : X ∈ labels n j) (ht : tiles j X ≤ 1)
    (ho : Near X d (X₀ c)) (hp : distant (d+spanR j+reach0 j) X₀ Y₀) :
    ‖u X-w X‖ ≤ δ := by
  by_cases h : Near X (reach0 j) (X₀ a)
  · exact hl X hx (inside ht h)
  rw [hu X hx ht h (alone ht ho (hp c b)),hw X hx ht h (alone ht ho (hp c (!b))),
    sub_self,norm_zero]
  exact hδ

theorem successive (hu : localPair j (X₀ a) (Y₀ b) u f)
    (hw : localPair j (X₀ a) (Y₀ (!b)) w f) (hδ : 0 ≤ δ)
    (hl : close j (X₀ a) δ u w) (hx : X ∈ labels n j) (ht : tiles j X ≤ 1)
    (ho : Near X d (X₀ c)) (hp : distant (d+spanR j+m*shiftDist j k+reach0 j) X₀ Y₀) :
    agree (edges n j k) (labels n j) (nextCap j k) δ u w m X := by
  induction m generalizing d X with
  | zero =>
    rw [agree]
    exact across hu hw hδ hl hx ht ho (by simpa using hp)
  | succ m ih =>
    rw [Nat.succ_mul] at hp
    rw [agree]
    have he : distant (d+spanR j+reach0 j) X₀ Y₀ := by
      intro v z
      exact lt_of_le_of_lt (by omega) (hp v z)
    refine ⟨across hu hw hδ hl hx ht ho he,hood_le hx ht k,?_⟩
    intro Y hy
    obtain ⟨hy,hu',hv⟩ := walk hx ht ho hy
    refine ih hy hu' hv ?_
    intro v z
    exact lt_of_le_of_lt (by omega) (hp v z)

theorem rows (hu : localPair j (X₀ a) (Y₀ b) u f)
    (hw : localPair j (X₀ a) (Y₀ (!b)) w f) (hδ : 0 ≤ δ)
    (hl : close j (X₀ a) δ u w) (hs : distant (limitDist j k m) X₀ Y₀)
    (hx : X ∈ cluster j X₀) :
    agree (edges n j k) (labels n j) (nextCap j k) δ u w m X := by
  obtain ⟨hx,ht,_,ho⟩ := mem_filter.mp hx
  exact successive hu hw hδ hl hx ht ho hs

end Canopy
end Coarse
end Plaquette
