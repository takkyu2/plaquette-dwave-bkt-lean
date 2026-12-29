module

public import Plaquette.AshHelpers
import Mathlib.Tactic.NormNum

/-! Positive-temperature and pure-state d-wave eigenpairs in the two square crystals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Ash
open Crystal Iris.Solid Elm
set_option synthInstance.maxSize 4096
variable {n d : ℕ} {g δ c β : ℝ}

open Sheet Local
set_option maxHeartbeats 1200000

def turnSite (n d : ℕ) (b : Bool) (x : Grid n d × Position 64) :=
  (x.1,x.2.1,Iris.action b x.2.2)

theorem presentation {μ : Op (Electron n d) →ₗ[ℝ] ℝ}
    (h : SquareMode μ c) (δ g : ℝ) :
    Spec.Result.Selected (plain (squares 64 δ g) g n d) (Nut.sq n d 64) (turnSite n d)
      (probe n d) makePair (512*(volume n d-1)*c) μ := by
  refine selected (fun b => stack b δ g n d 64) ?_ (shape n d) h
  rintro b ⟨x,a,i⟩ s
  change relabel n d 64 b (x,a,Local.slot i s) = (x,a,Local.slot (Iris.action b i) s)
  rw [slot_at,Iris.turn_at]

theorem three (hd : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    Spec.Result.SquareModes 3 d tuned g 0.00507 (1/200) := by
  have hs := generator_sym (by omega : 0 < d) (by decide : 64+2*3 ≤ 70) g
  refine assemble hs (Nut.square (by decide : 0 < 3) he 64 tuned hg) _ ?_ ?_
  · intro β hb
    refine presentation (square (Elm.thermal _ β) (Time.law hs β)
      (by norm_num) (by decide) ?_) tuned g
    exact fun _ _ h => order_margin hd he hg hi hb.1 hb.2 h
  refine presentation (square (Elm.at_zero hs) (Time.bottom_law hs) (by norm_num)
    (by decide) ?_) tuned g
  exact fun _ _ h => (zero_corr hd he hg hi h).2.1

theorem two (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    Spec.Result.SquareModes 2 d tuned g 0.01105 (1+Real.log (((d+1:ℕ):ℝ)+1)) := by
  have hs := generator_sym hd (by decide : 64+2*2 ≤ 70) g
  refine assemble hs (Nut.square (by decide : 0 < 2) he 64 tuned hg) _ ?_ ?_
  · intro β hb
    refine presentation (square (Elm.thermal _ β) (Time.law hs β)
      (by norm_num) (by decide) ?_) tuned g
    exact fun _ _ h => planar_order hd he hg hi h (.inl (le_refl (d+1))) hb.2
  refine presentation (square (Elm.at_zero hs) (Time.bottom_law hs) (by norm_num)
    (by decide) ?_) tuned g
  exact fun _ _ h => (planar_zero hd he hg hi h).2.1

end Ash
end Plaquette
