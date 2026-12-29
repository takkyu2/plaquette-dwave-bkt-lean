module

public import Plaquette.FlashReflect
public import Plaquette.FarLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! A temperature-independent short probe, also for the finite-volume ground-state average. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

open Filter Topology

def width (t : ℝ) := min (1/20000) (t/(320000 * scale S σ))
def fee (g t : ℝ) := |price S σ g (width S σ t)| + scale S σ + 1

variable (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 1)

include hd he hg hi in
theorem short {K : Grid n d → Grid n d → ℝ}
    (hk : ∀ t : ℝ, 0 < t → ∃ β, 1 ≤ β ∧
      ∀ x y, |correlation (S.physical d g) β σ x y - K x y| ≤ t) :
    Far.Short (Far.reset K) (fee S σ g) := by
  constructor
  · intro t _
    have := scale_pos S σ
    unfold fee; positivity
  intro t ht
  obtain ⟨β,hβ,hK⟩ := hk (t/2) (by positivity)
  have hs := scale_pos S σ
  have hp : 0 < width S σ t := lt_min (by norm_num) (by positivity)
  have hu : width S σ t ≤ 1/20000 := min_le_left _ _
  have hw : width S σ t ≤ β := hu.trans (by linarith only [hβ])
  have hr := reflections S σ hd he hg hp hw
  refine ⟨Time.formOf (Far.reset (kernel S σ hd g β (width S σ t))),Far.reset_mirror hr,?_⟩
  apply Far.probe hr (infrared S σ hd he hg hp hw) (cap S σ hd hp.le hw g)
    (fun _ => by simp [Far.reset]) ht
  intro x y hne
  rw [Far.reset,ite_eq_right hne]
  have hb := (le_div_iff₀ (show 0 < 320000 * scale S σ by positivity)).mp
    (show width S σ t ≤ t/(320000 * scale S σ) from min_le_right _ _)
  have ha := near S σ hd hp.le hw hg.le hi hu hne
  exact (abs_sub_le _ (correlation (S.physical d g) β σ x y) _).trans
    (by linarith only [hb,ha,hK x y])

include hd he hg hi in
theorem finite (hb : 1 ≤ β) :
    Far.Short (Far.reset (correlation (S.physical d g) β σ)) (fee S σ g) := by
  apply short S σ hd he hg hi
  exact fun _ ht => ⟨β,hb,fun _ _ => by simpa using ht.le⟩

include hd he hg hi in
theorem ground :
    Far.Short (Far.reset (Far.raw (Time.bottom (S.physical_sym hd g)) (observable σ)))
      (fee S σ g) := by
  apply short S σ hd he hg hi
  intro t ht
  have hh (x y : Grid n d) :
      ∀ᶠ β : ℝ in atTop, |correlation (S.physical d g) β σ x y -
        Far.raw (Time.bottom (S.physical_sym hd g)) (observable σ) x y| ≤ t := by
    have h := Time.zero_temperature (S.physical_sym hd g)
      (observable σ x * (observable σ y)ᵀ)
    filter_upwards [Metric.tendsto_nhds.mp h t ht] with β hb
    rw [Real.dist_eq] at hb
    exact hb.le
  exact ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr fun x => eventually_all.mpr fun y => hh x y)).exists

end Flash
end Fold


end Dimer
end Mol
end Plaquette
