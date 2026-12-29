module

public import Plaquette.CircuitSafe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare elementary finite Poisson sums for a fixed real perturbation. Neither the marginal sign nor a scale recursion is an input. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

variable {D : Coarse.Background n} {w : Winding} {d m₀ : ℕ}

def mix (C : Circuit n α) (a : ℝ) (i j : ℕ) (f : α → ℝ) := fullSet a i j (C.pool f)
def run (C : Circuit n α) (a : ℝ) (i j : ℕ) (f : α → ℝ) (z : ℝ) (I : Flow n) (φ : Face n) :=
  let B := C.mix a i j f
  series (Theta.root a z) I φ B.gate B.list B.value (B.wt z)

def Agrees (C : Circuit n α) (D : Coarse.Background n) (f g : α → ℝ) :=
  ∀ i ∈ C.list, D.remote 0 (C.site i) → g i = f i

theorem Agrees.full (h : C.Agrees D f g) (z a : ℝ) (i j : ℕ) :
    SameOff D (C.mix a i j f).label (C.mix a i j f).list
      ((C.mix a i j f).wt z) ((C.mix a i j g).wt z) := by
  rintro (u|v|x) hi hr
  · rfl
  · rfl
  exact congrArg Complex.ofReal (h x (by simpa [mix,fullSet,Pool.join,pool] using hi) hr)

theorem Localized.compare [DecidableEq α] (h : C.Localized) (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m₀ w (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i j : ℕ) :
    ∃ z ∈ Theta.interval a, C.run a i j f z 0 0 ≠ 0 ∧
      ∀ (x y : Site n) (w' : Winding) (g : α → ℝ), shortBand n (levels d m₀) w' →
      (x=y ∨ 13440000 ≤ R (x-y)) → C.Budget a g → C.Agrees (wireData x y w') f g →
      let Q := C.run a i j g z (Height.field x y w') (Height.offset x y w') / C.run a i j f z 0 0
      ‖Q-1‖ ≤ 1/10 ∧ (x=y → ‖Q-1‖ ≤ 5*ε) := by
  have hh := (wide_schedule ha.large hb.2.1).1.patch
  have hv : 6 < side n := by simp only [spanR,pow_zero,mul_one] at hh;omega
  have ht := tour ha.big hv (C.plain f) (C.higher f) (C.smooth f _)
    (fun _ hx => h.safe ha.big hx hf) (fun _ _ => full_sym (hp.moves _ _) a i j) d
  obtain ⟨z,hz,h₁,h₂⟩ := Tour.compare ht ha hb he
  refine ⟨z,hz,h₁,fun x y w' g hw hxy hg hs => ?_⟩
  exact h₂ x y w' _ hw hxy (ready ha.big hz (h.safe ha.big hz hg) (C.plain g) i j) (hs.full z a i j)

end Circuit

end Seed
end Plaquette
