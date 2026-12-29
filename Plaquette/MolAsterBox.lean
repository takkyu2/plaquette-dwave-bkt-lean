module

public import Plaquette.MolAsterGrid
public import Plaquette.AlderScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Normalized four-probe determinant for the grand canonical electronic model. -/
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

theorem four_box (ht : 0 < τ) (ht' : τ ≤ 1/100) (he : 0 ≤ ε)
    (hp : Seed.Reed.Tune n (width P c) ε τ N l₁)
    (hn : ∀ w, Horizon.near n (twice w) → Coarse.Background.shortBand n (l₁+1) w)
    (hc : Alder.Prepared (expense P r m c) (bound c) (scaleD P) τ n) :
    ∃ K, Alder.Box (hub P r m c) (corner r) P.β (expense P r m c) (bound c) (scaleD P)
      τ ε K (Coarse.Firth.floor N l₁) n := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let A := Cable.coat (width P c) (activity (n:=n) h.length (fun _ => f) P)
  have hA := h.supplied n f hf
  obtain ⟨k,hk,hc₀⟩ := hp
  have h₁ := packet_fair hA.1 h.rate
  obtain ⟨z,hz,hz'⟩ := hc₀ _ h₁.1 h₁.2.1 h₁.2.2.1
  have hall : AllAt P c r m n A (common h.length P n m) ε z :=
    ⟨hA,he,hz,k,hk,hz'.1⟩
  obtain ⟨_,hu,hl⟩ := h.natural_range hz
  have hb := h.initial hA
  have h₀ : exactSum (width P c) (packet A) 0 0 0 ≠ 0 := by
    intro hh
    dsimp [A] at hh
    rw [hh,mul_zero,sub_zero,abs_one] at hb
    exact hc.free.not_ge hb
  have g : Alder.Valid (width P c) ε τ z k N l₁ (packet A) := ⟨⟨hk,hn⟩,hz',h₀⟩
  refine ⟨_,hl,hu,(h.together hall).1,?_⟩
  intro X Y I J hd
  obtain ⟨U,hU,hm⟩ := h.four_sources f hf hd I J
  let W (i j : Bool) := pairRatio (hub P r m c) none P.β
    (corner r (I i)) (corner r (J j)) (X i) (Y j)
  have hg := Seam.grand n r m
  exact Alder.physical (f:=W) g hU (scaleD_pos h.ok) ht ht' hc hl hu hb
    (fun i j => h.marked_error (hm i j).1 (hm i j).2)
    (fun i j => pair_ratio_tail _ _ _ hg h.e.le _ _ _ _)
    (fun i j w hw => (h.both w hw).2 _ _ _ _)
    (fun i j => charge_sum _ _ _ hg _ _ _ _)

theorem boxes :
    Alder.Boxes (hub P r m c) (corner r) P.β (expense P r m c) (bound c) (scaleD P) := by
  intro τ ht ht'
  obtain ⟨N,l,E,h₁,h₂,h₃⟩ := Seed.Reed.tune h.rate ht
  refine ⟨Coarse.Firth.floor N l,E,h₁,h₂,?_⟩
  filter_upwards [h₃,Alder.narrow_event l,
    Alder.prepared (expense P r m c) (bound c) (scaleD_pos h.ok) ht] with n h₄ h₅ h₆
  exact h.four_box ht ht' (h₂ n) h₄ h₅ h₆

end Window

end Track
end Mol
end Plaquette
