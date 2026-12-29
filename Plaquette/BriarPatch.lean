module

public import Plaquette.Briar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Sufficient geometric tests uniform over the reference trajectory. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Briar
open Harmonic Canopy Background Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}

variable {R L K : ℕ} {δ : ℝ} {x₀' y₀' : Bool → Site n} {w : Bool → Bool → Winding} {G₀ : Bool → Bool → Batch n}


def Shares (s h ε : ℝ) (D H : Background n) (G F : Batch n) (o : Site n) (R : ℕ) :=
  ∃ δ t, 0 ≤ δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧ Ground s h t δ D H G F o R

def spaceAt (J : ℕ → ℕ) (i : ℕ) :=
  max (J i) (max (J (i+1)) (space J i (patchSize (J i))))

def feeAt (J : ℕ → ℕ) (i : ℕ) := fee J i (patchSize (J i))

theorem spot (gs : Shares s h ε D H G F o R)
    (g : evolve D s h J p G m) (f : evolve H s h J p F m)
    (hz : J 0 = 0) (hh : 0 ≤ h) (hi : i < m) (hd : spaceAt J i ≤ R) :
    Canopy.close (J i) o (ε*feeAt J i)
      ((stage D s h J p G i).cash (J i)) ((stage H s h J p F i).cash (J i)) := by
  obtain ⟨δ,t,he,hδ,hu,gs⟩ := gs
  rw [spaceAt,max_le_iff,max_le_iff] at hd
  have a := g i hi
  have p₀ := gs.data _ hd.1 _ hd.2.1 _ ((space_ge ..).trans hd.2.2)
  have hl := keep gs g f hz he hu hh hi.le hd.2.2
  have h₀ := at_patch a.stable p₀ he hh a.grows (fee_ge ..) hl
  exact fun X hx hs => (h₀ X hx hs).trans
    (mul_le_mul_of_nonneg_right hδ (zero_le_one.trans (fee_ge ..)))

def board (x y : Bool → Site n) (w : Bool → Bool → Winding) (a b : Bool) :=
  wireData (x a) (y b) (w a b)

structure Square (s h ε : ℝ) (x y : Bool → Site n) (w : Bool → Bool → Winding)
    (G : Bool → Bool → Batch n) (R : ℕ) : Prop where
  rows : ∀ a, Shares s h ε (board x y w a a) (board x y w a (!a))
    (G a a) (G a (!a)) (x a) R
  cols : ∀ b, Shares s h ε (board x y w b b) (board x y w (!b) b)
    (G b b) (G (!b) b) (y b) R

def cost (J : ℕ → ℕ) (i l : ℕ) (ε : ℝ) :=
  Polymer.Orchard.bill (nextCap (J i) (J (i+1))) (ε*feeAt J i) l *
    Polymer.Orchard.crossPrice (Canopy.capacity (J i))

def scope (J : ℕ → ℕ) (i l : ℕ) :=
  max (spaceAt J i) (limitDist (J i) (J (i+1)) l)

end Briar
end Coarse
end Plaquette
