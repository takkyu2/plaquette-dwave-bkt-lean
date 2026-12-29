module

public import Plaquette.MolTrackNear
public import Plaquette.AlderFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Moving a probe changes no activity away from the two probe sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor NormedSpace
variable {J O ρ : Type} [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
  [Fintype ρ] [DecidableEq ρ]
  (P : Tuning) (S : Shifts J O) (L : Seating (Point n r) J ρ) (F : Point n r → ℕ → Crown.Tag J)
  {Y : Sq (Fock ρ)}

open Height Coarse Coarse.Background Seed Seed.Coat
variable {A B : Part n}

theorem misses_both (h : Far reachFactor (region seats A) {x,y})
    (hv : v ∈ (layout n hr).support (Cable.strip (Fin (r+1)) A)) :
    v.1 ∉ ({x,y}:Height.Label n) := by
  intro hf
  obtain ⟨t,ht,hu⟩ := supported_near hr hv
  have he := h t ht v.1 hf
  rw [reverse_dist] at he
  exact (not_lt_of_ge (hu.trans (by norm_num [reachFactor] : 1 ≤ reachFactor))) he

omit [DecidableEq O] in
theorem off_activity {H : Point n r → ℕ → Crown.Tag J}
    (h : ∀ v : Point n r, v.1 ∉ ({x,y}:Height.Label n) → H v = F v) :
    ∀ A, Far reachFactor (region seats A) {x,y} → ∀ u, On A u →
      Mol.Cellar.Wire.electronic P (layout n hr) S L H A u =
        Mol.Cellar.Wire.electronic P (layout n hr) S L F A u := by
  intro A ha z _
  have he : sourceBlock P L H ((layout n hr).support (Cable.strip (Fin (r+1)) A)) =
      sourceBlock P L F ((layout n hr).support (Cable.strip (Fin (r+1)) A)) :=
    pack_congr fun v hv => by simp only [h v (misses_both hr ha hv)]
  simp only [Mol.Cellar.Wire.electronic,Beads.roll,Mol.Cellar.Wire.extract,he]

end Track
end Mol
end Plaquette
