module

public import Plaquette.IntegerCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Projection to a current, or any other grading, by exact grouping of a summable series. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


variable {I J : Type} {f : I → ℂ} {c : ℂ}

def grouped (p : I → J) (a : I → ℂ) (y : J) :=
  ∑' i : {i // p i = y}, a i

theorem combine (p : I → J) (h : HasSum f c) : HasSum (grouped p f) c := by
  have hh := (Equiv.sigmaFiberEquiv p).hasSum_iff.mpr h
  apply hh.sigma
  intro j
  exact (hh.summable.sigma_factor j).hasSum

theorem combine_mul (p : I → J) (a : I → ℂ) (q : J → ℂ) {c : ℂ}
    (h : HasSum (fun i => q (p i) * a i) c) :
    HasSum (fun j => q j * grouped p a j) c := by
  have hh := combine p h
  apply hh.congr_fun
  intro j
  unfold grouped
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by simp only [i.property]

theorem group_zero (p : I → J) (a : I → ℂ) {j : J}
    (h : ∀ i, p i = j → a i = 0) : grouped p a j = 0 := by
  have hz : (fun i : {i // p i = j} => a i) = fun _ => 0 := funext fun i => h i i.property
  rw [grouped,hz,tsum_zero]

end Harmonic
end Plaquette
