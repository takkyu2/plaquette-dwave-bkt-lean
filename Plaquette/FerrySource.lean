module

public import Plaquette.TrackNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A close second electronic insertion lies inside the exceptional neighborhood of the first endpoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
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

variable {z' : Site n}

theorem misses_close (hxy : R (x-y) ≤ 13440000) (hxz : x ≠ z')
    (h : Far reachFactor (region seats A) (faultsOf x z'))
    (hv : v ∈ (layout n hr).support (Cable.strip (Fin (r+1)) A)) :
    v.1 ≠ x ∧ v.1 ≠ y := by
  obtain ⟨t,ht,hu⟩ := supported_near hr hv
  have he := h t ht x (by simp [faultsOf,hxz])
  have hh := chain_dist x v.1 t
  rw [reverse_dist t x,show reachFactor = 20000000000 from rfl] at he
  constructor <;> intro hm <;> rw [hm] at hu hh
  · rw [sub_self,R_zero] at hh;omega
  omega

omit [DecidableEq O] in
theorem nearby_sources (hxy : R (x-y) ≤ 13440000) (hxz : x ≠ z') {H : Point n r → ℕ → Crown.Tag J}
    (h : ∀ v : Point n r, v.1 ≠ x ∧ v.1 ≠ y → H v = F v) :
    Cable.Agrees x z' (Wire.electronic P (layout n hr) S L F)
      (Wire.electronic P (layout n hr) S L H) := by
  intro A ha z _
  have he : sourceBlock P L H ((layout n hr).support (Cable.strip (Fin (r+1)) A)) =
      sourceBlock P L F ((layout n hr).support (Cable.strip (Fin (r+1)) A)) :=
    pack_congr fun v hv => by simp only [h v (misses_close hr hxy hxz ha hv)]
  simp only [Wire.electronic,Beads.roll,Wire.extract,he]

end Track
end Plaquette
