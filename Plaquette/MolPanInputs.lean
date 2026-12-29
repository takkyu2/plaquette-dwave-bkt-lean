module

public import Plaquette.MolPanWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! One unmarked activity array for every inner pair in the same box. -/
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

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

def Shared (P : Tuning) (c : ℝ) (r m n : ℕ) (A : Errors n) (L : ℝ) :=
  Fair (width P c) 0 0 A A ∧
  Odd.Draw (width P c) L 0 0 A (loops (hub P r m c) none P.β) ∧
  ∀ (x y : Site n), x ≠ y → ∀ i j, ∃ H, Fair (width P c) x y A H ∧
    Odd.Draw (width P c) (scaleD P * L) x y H
      (pairWeight (hub P r m c) none P.β (corner r i) (corner r j) x y)

namespace Window
include h
theorem active (fresh : ∀ v, Fresh (F v) P.p) :
    Cable.control (width P c) (toll c r) (Fin (r+1))
      (activity h.length F P) := by
  have hp := B.prepared
  rw [← h.count,← h.cap] at hp
  obtain ⟨hx,hu⟩ := link_match h.large h.lambda h.ok.setting h.cap
  exact hp.control (layout n h.length) (allShifts m) (installAll n r m) h.ok fresh hx hu

theorem supplied (n : ℕ) (f : ℕ → Copy m) (hf : Fresh f P.p) :
    Shared P c r m n
      (Cable.coat (width P c) (activity h.length (fun _ => f) P)) (common h.length P n m) := by
  let A := activity (n:=n) h.length (fun _ => f) P
  have hh := h.active (n:=n) (fun _ => f) (fun _ => hf)
  have hs : Cable.Symmetric A := Primal.symmetric h.length (physical n r m) P f
  have hi : Seed.Coat.Inputs A := activity_inputs h.length P _ _ _
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  refine ⟨?_,
    Cable.draws _ _ (fun _ ht => target_loop h.length h.ok (fun _ => f) h.cheap.fixed ht),?_⟩
  · exact Cable.coat_fair ha hb hc hh hh hi hi hs (fun _ _ _ _ => rfl)
  intro x y hne i j
  obtain ⟨g,h₁,eg⟩ := Crown.reserve (J:=Label m) i (enough_labels h.ok)
  obtain ⟨u,h₂,eu⟩ := Crown.reserve (J:=Label m) j (enough_labels h.ok)
  let G : Point n r → ℕ → Copy m := fun v => if v.1=x then g else if v.1=y then u else f
  have hg (v : Point n r) : Fresh (G v) P.p := by
    dsimp [G];split_ifs <;> assumption
  have hx : G (joint r x) 0 = i := by simp [G,Plaquette.Track.joint,h₁]
  have hy : G (joint r y) 0 = j := by simp [G,Plaquette.Track.joint,h₂,hne.symm]
  refine ⟨_,Cable.coat_fair ha hb hc hh (h.active G hg) hi (activity_inputs h.length P _ _ _) hs
    (activity_agrees h.length P _ _ _ ?_),Cable.draws _ _ ?_⟩
  · intro v hv
    simp [Coarse.Background.faultsOf,hne] at hv
    simp [G,hv.1,hv.2]
  intro z hz
  simpa only [hx,hy] using target_pair h.length h.ok G h.cheap.fixed hne hz

theorem shared (n : ℕ) : ∃ A L, Shared P c r m n A L := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  exact ⟨_,_,h.supplied n f hf⟩

end Window

end Track
end Mol
end Plaquette
