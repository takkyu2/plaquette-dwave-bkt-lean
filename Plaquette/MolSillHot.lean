module

public import Plaquette.MolSillFixed
public import Plaquette.MolBarResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential clustering and vanishing canonical stiffness of the same molecular model. -/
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

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

namespace Tide

open Net
variable {k : ℕ}

def Hot (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β : ℝ) :=
  ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ, Tendsto (filling r m j) atTop (𝓝 ρ) →
    (∀ᶠ n in atTop, ∀ x y : Site n,
      (∀ i l, |corr G (some (j n)) β (corner r i) (corner r l) x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
      |avgCorr G (corner r) (some (j n)) β x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
    ∀ i, Tendsto (fun n => stiffness G n (some (j n)) β i) atTop (𝓝 0)

theorem tile_count (n r m : ℕ) : Mol.Alcove.tiles n r m = 2 * size n r m := by
  have he := Mol.Alcove.all_modes n r m
  rw [modes] at he
  linarith

theorem Range.in_band (h : Range n r m k) : Mol.Alcove.Band n r m k := by
  rw [Mol.Alcove.Band,tile_count]
  push_cast
  constructor <;> linarith only [h.1,h.2,size_pos n r m]

theorem allowed (B : Provision c r m) (hr : 2 ≤ r)
    (l : Levels) (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : β*g^2 ≤ Seam.hotScale r m) :
    let G := Molecule.model r m l.U l.d l.μ l.t l.α g c 0
    ∀ᶠ n in atTop, ∀ k, Range n r m k → control G n (some k) β := by
  intro G
  let P : Tuning := ⟨l,l.U,l.d,0,coupling c r m,β,g,0,B.p,maximumX c r⟩
  have hv : Seam.Cheap P r m c :=
    ⟨⟨rfl,rfl⟩,hr,wired rfl,B.unit.trans (by norm_num),(by change |(0:ℝ)| ≤ _; norm_num),hg.le,
      (le_min_iff.mp (le_min_iff.mp ht).2).1⟩
  have hz : Mol.Track.chemical P = 0 := by simp [Mol.Track.chemical,Mol.Track.bias,P]
  have he : hub P r m c = G := by rw [hub,hz]
  rw [← he]
  filter_upwards [Mol.Alcove.fixed hv rfl hβ.le hb] with n hn k hk
  exact hn _ hk.in_band (Bank.charge_ok hk.ok)

theorem scaled_hot (B : Provision c r m) (hr : 2 ≤ r)
    (l : Levels) (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : β*g^2 ≤ Seam.hotScale r m) :
    Hot (Molecule.model r m l.U l.d l.μ l.t l.α g c 0) β := by
  let G := Molecule.model r m l.U l.d l.μ l.t l.α g c 0
  intro ρ h₁ h₂ j hj
  have hs := band h₁ h₂ hj
  have hm : ∀ᶠ n in atTop, valid (Modes n r m) (some (j n)) ∧ control G n (some (j n)) β := by
    filter_upwards [hs,allowed B hr l hg ht hβ hb] with n hn hf
    exact ⟨Bank.charge_ok hn.ok,hf _ hn⟩
  constructor
  · filter_upwards [hm] with n hn x y
    have he := exponential_of_control G hn.1 hn.2
    exact ⟨fun i l => he _ _ x y,average_bound G _ _ _ x y fun i j => he _ _ x y⟩
  intro i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (residual_zero β)
    (Eventually.of_forall fun n => abs_nonneg _)
    (hm.mono fun n hn => stiffness_of_control G hn.1 hβ hn.2 i)

end Tide

end Track
end Mol
end Plaquette
