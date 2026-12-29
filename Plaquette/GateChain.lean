module

public import Plaquette.GateControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An insertion can be a single sum over charges, independent of the current and of the active subset. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

open Cable
variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Fintype V]

def spread (J : Type) (j : Current n) : Freq (Bond n × J) := fun p => j p.1

def roll (f : Finset (Bond n × J) → Freq (Bond n × J) → ℝ) : Errors n :=
  fun D j => f (strip J D) (spread J j)

theorem spread_cut (D : Part n) (j : Current n) :
    spread J (cut D j) = cut (strip J D) (spread J j) := by
  funext p
  simp only [cut,spread,mem_strip]

theorem roll_control {a : ℝ} {ends : Bond n × J → Finset V}
    {H : Finset (Bond n × J) → (Bond n × J → ℂ) → ℂ}
    {f : Finset (Bond n × J) → Freq (Bond n × J) → ℝ}
    (hs : ∀ A, Sparse A ends) (hx : Cutoff ε c C L R)
    (hh : ∀ D, LocalSeries D (H D) (fun j => ↑(f D j)))
    (hp : ∀ A z, band2 z → Turned A ends
      (pad (fun e => ray (Fintype.card J * (2*a^2)) (z e)) (fun D => H D z) A)
      R C c L (need ε c)) : Cable.control a ε J (roll f) := by
  intro u
  refine ⟨fun D => f D (cut D (spread J u)),fun D => ?_,fun A => ?_⟩
  · rw [slice,roll,spread_cut]
  exact control_coeff (hs A) hx (fun D _ => (hh D).reads) (hp A) (spread J u)

end Beads
end Plaquette
