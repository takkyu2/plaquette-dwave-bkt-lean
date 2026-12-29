module

public import Plaquette.BirchJet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Derivatives of a matrix acting on a moving eigenvector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {f g : ℂ → ℂ} {a b c d x y : ℂ}

theorem Jet.same (hf : Jet f x a b) (hg : Jet g y c d) (h : f =ᶠ[𝓝 0] g) :
    a = c ∧ b = d :=
  ⟨hf.first.symm.trans (h.deriv_eq.trans hg.first),
    hf.second.symm.trans (h.deriv.deriv_eq.trans hg.second)⟩

theorem Jet.sum {ι : Type} {F : ι → ℂ → ℂ} {u v w : ι → ℂ}
    (s : Finset ι) (h : ∀ i, Jet (F i) (u i) (v i) (w i)) :
    Jet (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

variable {ι : Type} [Fintype ι] {A : ℂ → Matrix ι ι ℂ} {x : ι → ℂ} {e : ℂ}

theorem entry {u : ℂ → ι → ℂ} (h : AnalyticAt ℂ u 0) (i : ι) :
    AnalyticAt ℂ (fun z => u z i) 0 :=
  (contDiffAt_pi.mp (h.contDiffAt (n:=ω)) i).analyticAt

theorem coordinates {B C D : Matrix ι ι ℂ} {v : ℂ → ι → ℂ} {y z : ι → ℂ}
    (h : ∀ i j, Jet (fun t => A t i j) (B i j) (C i j) (D i j))
    (hv : ∀ j, Jet (fun t => v t j) (x j) (y j) (z j)) (i : ι) :
    Jet (fun t => (A t *ᵥ v t) i) ((B *ᵥ x) i)
      ((C *ᵥ x + B *ᵥ y) i) ((D *ᵥ x + (2:ℂ) • (C *ᵥ y) + B *ᵥ z) i) := by
  have hh := Jet.sum univ (fun j => (h i j).mul (hv j))
  simp only [sum_add_distrib,mul_assoc,← Finset.mul_sum] at hh
  exact hh

end Birch
end Plaquette
