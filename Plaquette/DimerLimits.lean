module

public import Plaquette.DimerCondensate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Thermodynamic lower bounds in the order of limits for the original d-wave operator. -/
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


open Filter Topology
open Crystal.Light (vol vol_pos)

def densityAt (H : Op (Sites n d)) (β : ℝ) (σ : Option Bool) :=
  (∑ x, ∑ y, correlation H β σ x y) / vol n d ^ 2

theorem observable_norm (σ : Option Bool) (x : Grid n d) : ‖observable σ x‖ ≤ 1 := by
  cases σ with
  | some i => exact (raw (x,i)).pairD_cap
  | none =>
    rw [observable,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    unfold dPlus
    linarith only [plus_cap (raw (x,false)).pairD_cap (raw (x,true)).pairD_cap]

theorem density_cap {H : Op (Sites n d)} (h : H.IsSymm) (β : ℝ) (σ : Option Bool) :
    densityAt H β σ ≤ 1 := by
  rw [densityAt,div_le_iff₀ (sq_pos_of_pos (vol_pos _ _)),one_mul]
  have he (x y : Grid n d) : correlation H β σ x y ≤ 1 := by
    apply le_trans (le_abs_self _)
    refine ((Time.law h β).bound _).trans ?_
    have ht : ‖(observable σ y)ᵀ‖ ≤ 1 := by rw [norm_tr];exact observable_norm σ y
    exact (product_le (observable_norm σ x) ht).trans (by norm_num)
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => he x y).trans ?_
  simp [vol,sq]

namespace Solid
variable (S : Solid n) {g β : ℝ}

theorem bounds (he : Even d) (hl : 10^24 ≤ d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hb : 0 < β) (hc : Light.Aurora.start n d ≤ β*g^2) (σ : Option Bool) :
    densityAt (S.physical d g) β σ ∈ Set.Icc (0.000105:ℝ) 1 := by
  refine ⟨?_,density_cap (S.physical_sym (by omega) g) _ _⟩
  rw [densityAt,le_div_iff₀ (sq_pos_of_pos (vol_pos _ _)),total_square]
  exact (S.condensed he hl hg hi hb hc).1 σ

theorem ground_density (he : Even d) (hl : 10^24 ≤ d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (σ : Option Bool) :
    liminf (fun β => densityAt (S.physical d g) β σ) atTop ∈ Set.Icc (0.000105:ℝ) 1 := by
  have ht := (Time.zero_temperature (S.physical_sym (by omega : 0 < d) g)
    ((∑ x, observable σ x) * (∑ y, observable σ y)ᵀ)).div_const (vol n d^2)
  have ha : Tendsto (fun β => densityAt (S.physical d g) β σ) atTop
      (𝓝 (uniformMass (Time.bottom (S.physical_sym (by omega : 0 < d) g)) σ / vol n d^2)) := by
    simp only [densityAt,total_square];exact ht
  rw [ha.liminf_eq]
  apply isClosed_Icc.mem_of_tendsto ha
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Light.Aurora.start n d/g^2)] with β hb hc
  exact S.bounds he hl hg hi hb ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc) σ

end Solid

end Dimer
end Mol
end Plaquette
