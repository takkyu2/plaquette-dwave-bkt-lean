module

public import Plaquette.AnyProbe
public import Plaquette.VeilLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Take the mixed finite difference before separating the two components of a complex trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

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
    (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (t : AnglesR) (A : Finset (Bond n)) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    ‖mob (fun s => run c n β t s B) A‖ ≤ 2 * (τ/4)^A.card * baseZ c n none β t := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have h : Physical (pan c n t) q U d g lam (Local.potential l U d g γ) :=
    pan_physical n t r m q U d g lam _
  refine parts_zero _ _ fun z hz => ?_
  have hb' : Quiet (pan c n t).p (dbl (z • liftR B)) := hB.quiet z hz
  have hh := h.any hb' hl hlam hγ hg hg' hβ hb ht ht' A
  simp only [see_pan,pan_identity,twice_re] at hh
  exact hh

end Odd
end Plaquette
