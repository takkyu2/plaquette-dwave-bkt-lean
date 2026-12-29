module

public import Plaquette.CoatSym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! After two compactness arguments the same comparison holds directly for arrays of local errors, with no auxiliary shift variables. -/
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

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

open Circuit Coarse.Background

abbrev ModelSum (n : ℕ) := Errors n → Site n → Site n → Winding → ℝ

def Check (a ε : ℝ) (j : ℕ) (F : Errors n) (z : ℝ) (X : ModelSum n) :=
  ∀ (x y : Site n) (v : Winding) (H : Errors n), shortBand n j v →
    (x=y ∨ 13440000 ≤ R (x-y)) → Inputs H → budget a H → Common x y F H →
    let Y := pay a z x y v * (X F 0 0 0:ℂ)
    Gap (X H x y v) Y (1/10) ∧ (x=y → Gap (X H x y v) Y (5*ε))

theorem Check.limit {Y : ℕ → ModelSum n} {Z : ModelSum n}
    (ha : Big a) (hf : Inputs F) (hB : budget a F)
    (h : ∀ i, ∃ z ∈ Theta.interval a, Check a ε j F z (Y i))
    (ht : ∀ H, Inputs H → budget a H → ∀ x y w,
      Tendsto (fun i => Y i H x y w) atTop (𝓝 (Z H x y w))) :
    ∃ z ∈ Theta.interval a, Check a ε j F z Z := by
  obtain ⟨z,u,e,hz,he,hk⟩ := pick h
  refine ⟨z,hz.target,fun x y v H hw hxy hh hb hq => ?_⟩
  have hr := (hz.pay ha x y v).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ht F hf hB 0 0 0).comp he))
  have hp := Complex.continuous_ofReal.continuousAt.tendsto.comp ((ht H hh hb x y v).comp he)
  have hu (k : ℕ) := hk k x y v H hw hxy hh hb hq
  exact ⟨Gap.pass hp hr (fun k => (hu k).1),fun hy => Gap.pass hp hr (fun k => (hu k).2 hy)⟩

theorem Inputs.compare {d₀ m₀ : ℕ} (hf : Inputs F) (hB : budget a F) (hs : Symm F)
    (ha : Stretch a (lengthR d₀)) (hb : Calibrated n d₀ m₀ w (Choices.tiny a) (other a) ε)
    (he : ε ≤ 1/100) :
    ∃ z ∈ Theta.interval a, Check a ε (levels d₀ m₀) F z (exactSum a) := by
  refine Check.limit (Y:=partialSum a) ha.big hf hB ?_ (fun _ _ h => h.take ha.big)
  intro N
  refine Check.limit (Y:=setup a N) ha.big hf hB ?_ (fun _ h _ => h.take ha.big N)
  intro i
  obtain ⟨z,hz,h⟩ := (localized n N (Theta.breadth i)).fixed (V:=load) ha hb he
    (hB.kit_bound ha.big _ _) (hs.acts _ _ _ _) (fun _ _ => rfl)
  exact ⟨z,hz,fun x y v H hw hxy _ hg hh =>
    h x y v _ hw hxy (hg.kit_bound ha.big N i) (hh.agrees _ _ _ _)⟩

end Coat

end Seed
end Plaquette
