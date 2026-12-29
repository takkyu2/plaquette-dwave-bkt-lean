module

public import Plaquette.DawnProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Singular two-by-two limits for any four mutually separated opposite endpoints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

open Height.Slate
variable {U W : ℕ → SpinWave.Point}

variable {A : ArrayOf Z} {X Y : Bool → ℕ → SpinWave.Point} {L : Bool → Bool → ℝ}
    {r s : Bool → Z}

def Singular (K : ℝ) (A : ArrayOf Z) :=
  ∀ (X Y : Bool → ℕ → SpinWave.Point) (r s : Bool → Z) (L : Bool → Bool → ℝ),
    (∀ i j, far (X i) (Y j)) →
    (∀ i j, Tendsto (fun k => scaled K (A (r i) (s j)) (X i k) (Y j k)) atTop (𝓝 (L i j))) →
    det L = 0

theorem separate (hφ : Tendsto φ atTop atTop) (hd : ∀ i j, far (X i) (Y j)) (D : ℕ) :
    ∀ᶠ k : ℕ × ℕ in grid, Coarse.Canopy.distant D
      (fun i => place (φ k.2) (X i k.1)) (fun j => place (φ k.2) (Y j k.1)) := by
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  refine eventually_curry_iff.mpr ?_
  filter_upwards [(hd i j).eventually (eventually_gt_atTop D)] with k hk
  filter_upwards [hφ.eventually (radius_eq (X i k) (Y j k))] with m hm
  exact hk.trans_eq hm.symm

theorem grid_ne : grid.NeBot := by
  constructor
  intro h
  have hu : ∀ᶠ _ in grid, False := by rw [h]; simp
  obtain ⟨_,hi⟩ := (eventually_curry_iff.mp hu).exists
  obtain ⟨_,he⟩ := hi.exists
  exact he

theorem Boxes.singular (h : Alder.Boxes G V β p M α) (hK : 0 < K) (hβ : 0 < β)
    (hr : Reads G β K) (hs : Samples G V β A) : Singular K A := by
  let _ := grid_ne
  intro X Y r s L hd ht
  have hh : lattice K ^ 2 * det L = 0 := by
    refine small_factor (r:=1/100) (b:=41*α^2) (by norm_num) ?_
    intro e he he'
    obtain ⟨D,k,f,hb⟩ := h.extract hK hβ hr he he'
    have hu (i j : Bool) := hb.probe hs (hd i j) (ht i j)
    have hv := (((hu false false).mul (hu true true)).sub
      ((hu false true).mul (hu true false))).abs
    rw [show lattice K ^ 2 * det L = lattice K * L false false * (lattice K * L true true) -
      lattice K * L false true * (lattice K * L true false) by unfold det; ring]
    refine le_of_tendsto hv ?_
    filter_upwards [separate hb.grows hd D] with u hu'
    have hz := hb.test u.2 (fun i => place (f u.2) (X i u.1))
      (fun j => place (f u.2) (Y j u.1)) r s hu'
    unfold det at hz
    simpa only [probe] using hz
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (Real.exp_pos _).ne')

end Alder
end Plaquette
