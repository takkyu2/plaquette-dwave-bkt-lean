module

public import Plaquette.MolAnyProbe
public import Plaquette.MolStablePair
public import Plaquette.ProbeReal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Probing the full complex trace at nonzero background angles. -/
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

theorem twice_re {E : Type} [DecidableEq E] (A : Finset E) (F : Finset E → ℂ) (z : ℂ) :
    mob (fun s => (↑(2 * (z * F s).re):ℂ)) A = ↑(2*(z * mob F A).re) := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp
  | @insert x A hx ih =>
    rw [mob_insert _ hx,mob_insert F hx,ih,ih,mul_sub,Complex.sub_re,mul_sub,Complex.ofReal_sub]

theorem parts_zero (x : ℂ) (M : ℝ)
    (he : ∀ z : ℂ, |z.re|+|z.im|=1 → ‖(↑(2*(z*x).re):ℂ)‖ ≤ M) : ‖x‖ ≤ M := by
  simpa using parts x 0 M (fun z hz => by simpa using he z hz)

theorem run_any (n : ℕ) (B : Sq (RealIndex n r m)) (hB : Test B)
    (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b τ)
    (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (t : AnglesR) (A : Finset (Bond n)) :
    let c := hub P r m c₀
    ‖mob (fun s => run c n β t s B) A‖ ≤ 2 * (τ/4)^A.card * baseZ c n none β t := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have h := pan_physical h₀ n t
  refine parts_zero _ _ fun z hz => ?_
  have hb' : Quiet (pan c n t).p (dbl (z • liftR B)) := hB.quiet z hz
  have hh := h.any hb' h₀.matchL (size_nn r m) h₀.pos hg' hβ hb ht ht' A
  simp only [see_pan,pan_identity,twice_re] at hh
  exact hh

end Seam
end Mol
end Plaquette
