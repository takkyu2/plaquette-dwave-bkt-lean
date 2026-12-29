module

public import Plaquette.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The averaged pair action is exactly the first and second insertion on a half-box. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {N n M : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (σ : U → Fin M → Local.Orb → W)


variable {g : ℝ}

omit [DecidableEq U] in
theorem ray_action (a : Layers d W P E) (s : Signs W) (z β : ℝ) (hg : 0 < g)
    (w : U → ℝ) (b : Bool) {p : Row d U → ℝ} (hp : SameSum (rim d) p (seamWeight b w)) :
    let A := wall a s g z (width (N := N) β)
    let D := code (N := N) (extendSite σ d)
    Represents (A.vacuum (reel N) n) (pulseV A D n) (pulseW A D n)
      (normalized M N p) (ray σ g N n w b) := by
  have hw : SameSum (liftIndex (rim d)) (normalized M N p) (coeff w b) := by
    intro f
    have he := spread_seam (M := M) (N := N) hp f
    simp only [normalized,Pi.smul_apply,smul_eq_mul,coeff,div_eq_inv_mul,mul_assoc,← Finset.mul_sum,he]
  apply represents hw (fun i => pairOp (reel N) n (wire σ g i))
  · exact fun i => ((wire_coupled σ a s z β hg i).single _ n).symm
  · exact fun i j => ((wire_coupled σ a s z β hg i).first _ n _).symm

omit [DecidableEq U] in
theorem rays_commute (g : ℝ) (N n : ℕ) (w : U → ℝ) :
    Commute (ray σ g N n w false) (ray σ g N n w true) :=
  assemble_comm _ (fun _ _ => pair_comm _ _ _ _) _ _

end Phase

end Surface
end Plaquette
