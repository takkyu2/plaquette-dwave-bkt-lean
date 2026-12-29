module

public import Plaquette.MolAsterOff
public import Plaquette.MolPanBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Select jointly consistent microscopic probe activities on a rectangle of four endpoint choices. -/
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

namespace Window
variable {N l₁ k : ℕ} {τ : ℝ} {X Y : Bool → Site n} {I J : Bool → Copy m}

include h

theorem four_sources (f : ℕ → Copy m) (hf : Fresh f P.p)
    (hd : Coarse.Canopy.distant (Coarse.Firth.floor N l₁) X Y) (I J : Bool → Copy m) :
    let A := Cable.coat (width P c) (activity (n:=n) h.length (fun _ => f) P)
    ∃ U : Bool → Bool → Errors n,
      Alder.SetOfFour (width P c) N l₁ (packet A) X Y (fun i j => packet (U i j)) ∧
      ∀ i j, Fair (width P c) (X i) (Y j) A (U i j) ∧
        Odd.Draw (width P c) (scaleD P * common h.length P n m) (X i) (Y j) (U i j)
          (pairWeight (hub P r m c) none P.β (corner r (I i)) (corner r (J j)) (X i) (Y j)) := by
  intro A
  have hh := h.active (n:=n) (fun _ => f) (fun _ => hf)
  have hs : Cable.Symmetric (activity (n:=n) h.length (fun _ => f) P) :=
    Primal.symmetric h.length (physical n r m) P f
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  choose g h₁ eg using (fun i => Crown.reserve (J:=Label m) (I i) (enough_labels h.ok))
  choose u h₂ eu using (fun j => Crown.reserve (J:=Label m) (J j) (enough_labels h.ok))
  let G (i j : Bool) (v : Point n r) := if v.1=X i then g i else if v.1=Y j then u j else f
  let U (i j : Bool) := Cable.coat (width P c) (activity h.length (G i j) P)
  have main (i j : Bool) : Fair (width P c) (X i) (Y j) A (U i j) ∧
      Odd.Draw (width P c) (scaleD P * common h.length P n m) (X i) (Y j) (U i j)
        (pairWeight (hub P r m c) none P.β (corner r (I i)) (corner r (J j)) (X i) (Y j)) := by
    have hne : X i ≠ Y j := by
      intro he
      have hh := hd i j
      rw [he,sub_self,R_zero] at hh
      omega
    have hg (v : Point n r) : Fresh (G i j v) P.p := by
      dsimp [G];split_ifs
      · exact eg i
      · exact eu j
      exact hf
    have hx : G i j (joint r (X i)) 0 = I i := by simp [G,Plaquette.Track.joint,h₁]
    have hy : G i j (joint r (Y j)) 0 = J j := by simp [G,Plaquette.Track.joint,h₂,hne.symm]
    refine ⟨Cable.coat_fair ha hb hc hh (h.active (G i j) hg) (activity_inputs h.length P _ _ _)
      (activity_inputs h.length P _ _ _) hs (activity_agrees h.length P _ _ _ ?_),Cable.draws _ _ ?_⟩
    · intro v hv
      simp [Coarse.Background.faultsOf,hne] at hv
      simp [G,hv.1,hv.2]
    intro z hz
    simpa only [hx,hy] using target_pair h.length h.ok (G i j) h.cheap.fixed hne hz
  refine ⟨U,⟨hd,(fun i j => packet_fair (main i j).1 ha),?_,?_⟩,main⟩
  · intro i
    refine Alder.moved (off_activity h.length P _ _ _ ?_) _
    intro v hv
    simp at hv
    simp [G,hv.1,hv.2]
  intro j
  refine Alder.moved (off_activity h.length P _ _ _ ?_) _
  intro v hv
  simp at hv
  simp [G,hv.1,hv.2]

end Window

end Track
end Mol
end Plaquette
