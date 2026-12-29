module

public import Plaquette.FrostMass
public import Plaquette.FrostKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Single-bin absolute estimates suffice for spatially constant fields. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Time
open Crystal.Canopy (UniformBound Part)

theorem expanded_cost (l : Levels) (hm : Mesh m δ) (hk : 0 < K) (b : Bool) :
    4^2 * ∑ t, ‖expanded l δ K m b t‖ ≤ (1/100)/2 := by
  have he : ∑ t, ‖expanded l δ K m b t‖ =
      4*Tide.amplitude*(∑ i : Fin m, ∑ j : Fin m, |mass l δ i j|) := by
    simp only [Expanded,Fintype.sum_prod_type,expanded,norm_mul,plain_norm,
      Complex.norm_real,Real.norm_eq_abs,← Finset.mul_sum,sum_const,card_univ,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [he,Tide.amplitude]
  linarith only [bins l hm]

theorem uniform_on (S : Solid n) (hd : 0 < d) (H : Op (Sites n d)) (hh : H.IsSymm)
    (hz : 0 < partition H β) (w : Window N m δ β) (hk : 0 < K) (p : Fin K → Fin N) :
    UniformBound (Bins.run H β δ) (circle N m) (ink S.l δ stage ∘ install p)
      (palette S.l δ K m)
      (rent S.l m δ) (partition H β) := by
  refine ⟨rent_nn ..,hz,fun v z => ?_⟩
  change ‖Grove.series _ _ _ (Canopy.value v (fun i _ => z i) (palette S.l δ K m))‖ ≤
    Real.exp (volume n d * Canopy.mass (palette S.l δ K m) (rent S.l m δ) v) * partition H β
  rw [physical]
  have hw := absolute S hd H hh hz w p
  refine ((hw.uniform (expanded S.l δ K m)).bound v z).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (volume_pos n d).le)) hz.le)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [budget_eq _ w.mesh hk]
  exact expanded_cost _ w.mesh hk _

theorem uniform (S : Solid n) (hd : 0 < d) (H : Op (Sites n d)) (hh : H.IsSymm)
    (hz : 0 < partition H β) (w : Window (R*K) m δ β) (hk : 0 < K) (s : Fin R) :
    UniformBound (Bins.run H β δ) (circle (R*K) m) (ink S.l δ stage)
      (Rose.tint (Tide.patch (move K m s) (Tide.attenuate (probe S.l δ K m))))
      (rent S.l m δ) (partition H β) := by
  apply Tide.uniform_patch
  exact uniform_on S hd H hh hz w hk (Tide.place s)

end Mol.Dimer.Fold.Frost
end Plaquette
