module

public import Plaquette.MolVeilRatio
public import Plaquette.ReadRed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Read the constrained microscopic current expansion at every even winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Flux Harmonic
variable {P : Cellar.Wire.Tuning} {c₀ : ℝ}

open scoped Classical
open Veil Seed.Coat Coarse.Choices Filter Topology
variable {a K L : ℝ} {F G : Errors n} {x y : Site n} {D : ℕ}
  {c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)} {B : Sq (RealIndex n r m)}

theorem draw_cut (h : Draw a L x y F (coeff c none β B)) (ha : Big a)
    (hf : Seed.Coat.budget a F) (hw : ∀ j, coeff c none β B j ≠ 0 → Source x y j)
    (w : Winding) :
    cutRecord c n β B (twice w) = L * exactSum a (packet F) x y w := by
  apply HasSum.tsum_eq
  refine ((current_has hf ha x y w).mul_left L).congr_fun fun j => ?_
  by_cases hs : Source x y j.val
  · by_cases hc : Clear (stains j.val) <;> simp [cutCoeff,h _ hs,hs,hc]
  have hh : coeff c none β B j.val = 0 := Classical.byContradiction fun he => hs (hw _ he)
  simp [cutCoeff,hh,hs]

theorem grand (n r m : ℕ) : valid (Mode n (Molecule.Orb r m)) none := fun _ he => by contradiction

def scale (c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)) (n : ℕ) (β L : ℝ) :=
  L / Z none (H c n) β / emptyW c none β n 0

theorem draw_bound (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b cap) (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b)
    (ha : Big a) (hf : Seed.Coat.budget a F) (hB : Test B) (w : Winding) :
    let c := hub P r m c₀
    Draw a (K*L) x y F (coeff c none β B) →
    (∀ j, coeff c none β B j ≠ 0 → Source x y j) →
    |Harmonic.joint c none β B (twice w) / emptyW c none β n 0 -
      K * (scale c n β L * exactSum a (packet F) x y w)| ≤
      prefactor (Harmonic.bare c β) * Veil.loss n := by
  intro c h hw
  have hp : placed c none β B (fun i => Flux.chart i ⬝ᵥ ((2:ℝ) • Height.source x y)) :=
    fun j hj i => by rw [Height.out_as_net,show Height.net (Height.realJ j) = _ from hw j hj]
  rw [show K * (scale c n β L * exactSum a (packet F) x y w) =
    cutRecord c n β B (twice w) / Z none (H c n) β / emptyW c none β n 0 by
      rw [draw_cut h ha hf hw,scale];ring]
  exact cut_ratio h₀ hg' hβ hb n (twice w) B hB _ hp

theorem unit_source (c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)) (n : ℕ) (β : ℝ) :
    ∀ j : Current n, loops c none β j ≠ 0 → Source 0 0 j := by
  intro j hj
  rw [Source,Height.closed_net (source_free c none β (grand n r m) hj)]
  simp [Height.source]

end Seam
end Mol
end Plaquette
