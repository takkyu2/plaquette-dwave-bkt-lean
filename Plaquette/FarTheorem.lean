module

public import Plaquette.FarLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Point order for every local limit, from an averaged lower bound and short-interval estimates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {D : ℕ → ℕ} {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}
variable {P : ℝ → ℝ} {G : Space n → Space n → ℝ} {p : ℝ}

def Controlled (K : Grid n d → Grid n d → ℝ) (P : ℝ → ℝ) (p : ℝ) :=
  Gram K ∧ Short K P ∧ p ≤ formOf K (mean n d)

theorem local_good (hk : ∀ᶠ i in atTop, Controlled (K i) P p) (hl : cluster K G) :
    Good G p := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    apply tendsto_nhds_unique (hl x y)
    exact (hl y x).congr' (hk.mono fun _ hi => hi.1.symm _ _)
  · intro x
    apply tendsto_nhds_unique (hl x x)
    exact tendsto_const_nhds.congr' (hk.mono fun _ hi => (hi.1.one _).symm)
  rintro _ ⟨J,hJ,x,w,hw,rfl⟩
  have ht : Tendsto (fun i => energy (K i) (fun j => embed (D i) (x j)) w)
      atTop (𝓝 (energy G x w)) := by
    exact tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun k _ =>
      (hl (x j) (x k)).const_mul (w j * w k)
  apply ge_of_tendsto ht
  filter_upwards [hk] with i hi
  exact hi.2.2.trans (affine_min hi.1 hi.2.1.mirror hw _)

theorem pointwise (hp : 0 ≤ p) (hd : Tendsto D atTop atTop)
    (hk : ∀ᶠ i in atTop, Controlled (K i) P p) (hl : cluster K G) :
    ∃ q : ℝ, p ≤ q ∧ q ≤ 1 ∧ ∀ a, Tendsto (G a) cofinite (𝓝 q) := by
  apply flat_limit (local_good hk hl) hp
  exact Flat.all (neighbor hd (hk.mono fun _ h => ⟨h.1,h.2.1⟩) hl)

end Far
end Crystal
end Plaquette
