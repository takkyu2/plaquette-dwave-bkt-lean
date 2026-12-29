module

public import Plaquette.MolTrackCoarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only the measured coarse current remains for the actual pair and partition insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor NormedSpace
variable {J O ρ : Type} [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
  [Fintype ρ] [DecidableEq ρ]
  (P : Tuning) (S : Shifts J O) (L : Seating (Point n r) J ρ) (F : Point n r → ℕ → Crown.Tag J)
  {Y : Sq (Fock ρ)}

def exactTrace (Y : Sq (Fock ρ)) (z : LinkField n) :=
  (exp (Mol.Cellar.Wire.field P (layout n hr) S L 1 (signal r z) univ univ) * tint _ Y).trace

def exactWeight (Y : Sq (Fock ρ)) (z : Current n) :=
  ticket P (layout n hr) S L univ (spread (Fin (r+1)) z) Y

def neutral (L : Seating (Point n r) J ρ) (Y : Sq (Fock ρ)) :=
  ∀ (e : Bond n) (k : Fin r), Commute (localN (plate L (middle e k))) Y

omit [DecidableEq O] in
theorem exact_laurent (h : neutral L Y) :
    Laurent (exactTrace hr P S L Y) (fun j => exactWeight hr P S L Y j) := by
  have ht : Laurent (fun z => (exp (Mol.Cellar.Wire.field P (layout n hr) S L 1 z univ univ) * tint _ Y).trace)
      (fun j => ↑(ticket P (layout n hr) S L univ j Y)) := by
    simp only [ticket,support_all,field_coeff]
    exact LineSeries.expansion _ _ _ _
  refine unroll ht fun w hw => constant_on_leg hr fun e k => ?_
  exact require_charge P (layout n hr) S L (v:=middle e k) (D:=univ) (j:=w) (Y:=Y)
    (by rw [Lattice.lie_eq_zero (h e k),zero_smul]) (by exact_mod_cast hw)

omit [DecidableEq J] in
theorem neutral_one : neutral L 1 := fun _ _ => Commute.one_right _

omit [DecidableEq J] in
theorem neutral_pair (x y : Site n) : neutral L (dPair L F (joint r x) (joint r y)) := by
  intro e k
  have hn (x : Site n) (b : Bool) :
      Commute (localN (plate L (middle e k)))
        ((plate L (joint r x) (F (joint r x) 0)).atSite (Mol.Cellar.source b)) := by
    apply numbers_away (one_here (seated L) (mem_singleton_self (joint r x)) _
      (source_even b)).away
    simp
  exact (hn x true).mul_right (hn y false)

theorem strip_full :
    Cable.strip (Fin (r+1)) (univ:Finset (Bond n)) = univ := by ext; simp

omit [DecidableEq O] in
theorem electronic_loop (h : Veil.Source 0 0 z) :
    electronic P (layout n hr) S L F univ z =
      reduced P (layout n hr) J O ρ univ * exactWeight hr P S L 1 z := by
  rw [Mol.Cellar.Wire.electronic,roll,strip_full,extract_loop P _ S L F (closed_balance hr h)]
  rfl

omit [DecidableEq O] in
theorem electronic_pair (hp : 1 ≤ P.p) (hne : x ≠ y) (h : Veil.Source x y z) :
    electronic P (layout n hr) S L F univ z =
      reduced P (layout n hr) J O ρ univ * ((ampD P.l P.r)⁻¹^2 *
        exactWeight hr P S L (dPair L F (joint r x) (joint r y)) z) := by
  rw [Mol.Cellar.Wire.electronic,roll,strip_full]
  have hu (x : Site n) : joint r x ∈ (layout n hr).support univ := by simp [support_all]
  exact extract_pair P _ S L F hp (hu x) (hu y) (mt joint_inj.mp hne) (pair_balance hr hne h)

end Track
end Mol
end Plaquette
