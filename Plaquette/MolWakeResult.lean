module

public import Plaquette.MolWakeTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both ensembles, both seam angles and all occupations in the canonical window. -/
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

open Wake (Flat)
theorem Provision.grand_flat (B : Provision c r m) (hr : 2 ≤ r)
    (l : Levels) {ν : ℝ} (hν : |ν| ≤ limitV l)
    (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : β*g^2 ≤ Seam.hotScale r m) :
    ∀ᶠ n in atTop, Flat (Molecule.model r m l.U l.d l.μ l.t l.α g c ν) n none β := by
  obtain ⟨γ,hγ,he⟩ := bias_real hν
  let P : Tuning := ⟨l,l.U,l.d,γ,coupling c r m,β,g,0,B.p,maximumX c r⟩
  have hv : Seam.Cheap P r m c :=
    ⟨⟨rfl,rfl⟩,hr,wired rfl,B.unit.trans (by norm_num),hγ.trans (by norm_num),hg.le,
      (le_min_iff.mp (le_min_iff.mp ht).2).1⟩
  have hy : hub P r m c = Molecule.model r m l.U l.d l.μ l.t l.α g c ν := by
    exact congrArg (Molecule.model r m l.U l.d l.μ l.t l.α g c) he
  rw [← hy]
  exact Still.reservoir hv hβ hb

theorem Provision.canonical_flat (B : Provision c r m) (hr : 2 ≤ r)
    (l : Levels) (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : β*g^2 ≤ Seam.hotScale r m) :
    let G := Molecule.model r m l.U l.d l.μ l.t l.α g c 0
    ∀ᶠ n in atTop, ∀ k, Tide.Range n r m k → Flat G n (some k) β := by
  intro G
  let P : Tuning := ⟨l,l.U,l.d,0,coupling c r m,β,g,0,B.p,maximumX c r⟩
  have hv : Seam.Cheap P r m c :=
    ⟨⟨rfl,rfl⟩,hr,wired rfl,B.unit.trans (by norm_num),(by change |(0:ℝ)| ≤ _; norm_num),hg.le,
      (le_min_iff.mp (le_min_iff.mp ht).2).1⟩
  have hz : Mol.Track.chemical P = 0 := by simp [Mol.Track.chemical,Mol.Track.bias,P]
  have he : hub P r m c = G := by rw [hub,hz]
  rw [← he]
  exact Still.fixed hv rfl hβ hb

end Track
end Mol
end Plaquette
