module

public import Plaquette.MolRigRatio
public import Plaquette.CableEndgame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Raw activity and pair comparison on the complete molecular array. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

include hP in
theorem enough_labels : P.p ≤ Fintype.card (Copy m) := by
  have ht : (P.p:ℝ) ≤ Fintype.card (Tag (Plaquette.Track.Label m)) := by
    have hr := hP.many
    have hl := hr.many.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hr.thin)
    linarith
  exact_mod_cast ht

def Raw (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (β a ε K : ℝ) (P T : Fin 4 → Molecule.Orb r m) (x y : Site n) :=
  ∃ (F H : Seed.Coat.Errors n) (L : ℝ), Seed.Coat.Inputs F ∧ Seed.Coat.Inputs H ∧
    Cable.Symmetric F ∧ Cable.Agrees x y F H ∧
    Cable.control a ε (Fin (r+1)) F ∧ Cable.control a ε (Fin (r+1)) H ∧
    (∀ j, Veil.Source 0 0 j → loops c none β j = L * F univ j) ∧
    (∀ j, Veil.Source x y j → pairWeight c none β P T x y j = K*L * H univ j)

variable (hm : Fixed P r m C)
include hP hr hm in
theorem raw (hs : Prepared (Plaquette.Track.Label m) (Copy m) ε P.cap P.p δ R₀)
    (hx : P.linkX (Copy m) = Fintype.card (Fin (r+1)) * (2*a₀^2))
    (hu : P.linkX (Copy m) ≤ P.cap) (hne : x ≠ y) (i j : Copy m) :
    Raw (hub P r m C) P.β a₀ ε (scaleD P) (corner r i) (corner r j) x y := by
  obtain ⟨f,hf,hf'⟩ := Crown.reserve (J:=Plaquette.Track.Label m) i (enough_labels hP)
  obtain ⟨g,hg,hg'⟩ := Crown.reserve (J:=Plaquette.Track.Label m) j (enough_labels hP)
  let H : Point n r → ℕ → Copy m := fun v => if v.1 = y then g else f
  have hh (v : Point n r) : Fresh (H v) P.p := by
    dsimp [H]; split <;> assumption
  have h₁ : H (joint r x) 0 = i := by simp [H,Plaquette.Track.joint,hne,hf]
  have h₂ : H (joint r y) 0 = j := by simp [H,Plaquette.Track.joint,hg]
  refine ⟨activity hr (fun _ => f) P,activity hr H P,common hr P n m,
    activity_inputs hr P _ _ _,activity_inputs hr P _ _ _,
    Primal.symmetric hr (physical n r m) P f,
    activity_agrees hr P _ _ _ ?_,hs.control (layout n hr) (allShifts m) (installAll n r m)
      hP (fun _ => hf') hx hu,
    hs.control (layout n hr) (allShifts m) (installAll n r m) hP hh hx hu,
    fun _ h => target_loop hr hP (fun _ => f) hm h,?_⟩
  · intro v hv
    exact ite_eq_right fun e => hv (by simp [Coarse.Background.faultsOf,hne,e])
  intro z h
  simpa only [h₁,h₂] using target_pair hr hP H hm hne h

end Track
end Mol
end Plaquette
