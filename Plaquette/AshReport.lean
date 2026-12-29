module

public import Plaquette.AshPlanes

/-! Direct macroscopic d-wave eigenmodes in both thermal traces and in the unique pure ground state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Ash
open Crystal Iris.Solid Elm
set_option synthInstance.maxSize 4096
variable {n d : ℕ} {g δ c β : ℝ}

open Mol.Dimer
open scoped Plaquette.Seven
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def moleculeSite (n d : ℕ) (b : Bool) (x : Index n d × Fin 7) :=
  ((x.1.1,!x.1.2),Spec.Result.exchange b x.2)

theorem molecular {m : Op (Sites n d) →ₗ[ℝ] ℝ} (h : Fold.DimerMode m)
    (U D μ t α r ξ ζ g : ℝ) :
    Spec.Result.Selected (Mol.Dimer.h n d U D μ t α r ξ ζ g)
      (Fold.spinSites n d) (moleculeSite n d) (Fold.probe n d) Density.createTwo
      (0.00168*volume n d) m := by
  refine selected ?_ ?_ (Fold.shape n d) h
  · intro b
    rw [← Direct.direct_h]
    exact Twin.h_at b n d _ _ _ _ _ _ _ _ _
  rintro b ⟨x,j⟩ s
  exact Twin.sends b x j s

theorem modes : Spec.Result.DWaveModes := by
  constructor
  · intro δ hδ g hg hi d he
    rw [Result.root_value (show Result.AtRoot δ from hδ)]
    exact ⟨fun hd => three hd he hg hi,fun hd => two hd he hg hi⟩
  intro n U D μ t α r ξ ζ hP g hg hi d he hl
  have hQ := Direct.genuine hP
  have h₀ := crystal_order hQ hg hi he hl
  obtain ⟨hs,ho⟩ := h₀.2
  have hp : Fold.probe n d = ∑ x : Grid n d, Spec.Dimer.observable none x := by
    simp only [Fold.probe,Direct.measure]
  rw [Direct.direct_h,← hp]
  refine assemble hs (Fold.dimer_pure hQ hg (by omega) he) _ ?_ ?_
  · intro β hb
    exact molecular (Fold.mode hQ (Elm.thermal _ β) (Time.law hs β) (h₀.1 β hb.1 hb.2))
      U D μ t α r ξ ζ g
  exact molecular (Fold.mode hQ (Elm.at_zero hs) (Time.bottom_law hs) ho) U D μ t α r ξ ζ g

end Ash
end Plaquette
