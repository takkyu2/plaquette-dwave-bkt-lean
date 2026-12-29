module

public import Plaquette.ElbowGrand
public import Plaquette.WaveLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! For a converging tilt, projection onto an integer particle number has the very same pair limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q d c : ℕ} {P : Tuning} {B : Provision c r m q}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Tide
open Angular Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

include h in
theorem plain_error {k : ℕ} (hk : Range n r m k) (hb : Bridge P n r m q k)
    {x y : Site n} (hxy : x ≠ y) (i j : Copy m) {T : ℝ}
    (hi : |corr (hub P r m q) none P.β (corner r i) (corner r j) x y| ≤ T) :
    |corr (neutral P r m q) (some k) P.β (corner r i) (corner r j) x y -
      corr (hub P r m q) none P.β (corner r i) (corner r j) x y| ≤
      River.allowance (expense P r m q) T n := by
  have ha := unshift P r m q
  have hv := lower h hk ha
  have hs : Sample (observable (corner r i) (corner r j) x y) :=
    Or.inr ⟨x,y,hxy,i,j,rfl⟩
  have ht := (paired_obs h hk hb ha i j hs).sum
    (charge_sum _ _ _ (Bank.charge_ok hk.ok) _ _ _ _) (charge_sum _ _ _ (Odd.grand n r m) _ _ _ _)
  simpa only [one_mul] using River.split hv.1 hv.2 ht (denom h hk hb ha)
    zero_le_one (River.scale_one _) (M:=T) (by rw [one_mul];exact hi)

include h in
theorem filter_pair (hv : ∀ᶠ n in atTop, Range n r m (j n) ∧ θ n ∈ fieldBand ∧
      Bridge (vary P σ (θ n)) n r m q (j n))
    (i q₀ : Copy m) {x y : SpinWave.Point} (hxy : x ≠ y) {z : ℝ}
    (hz : Tendsto (fun n => corr (hub (vary P σ (θ n)) r m q) none P.β
        (corner r i) (corner r q₀) (SpinWave.place n x) (SpinWave.place n y)) atTop (𝓝 z)) :
    Tendsto (fun n => corr (neutral P r m q) (some (j n)) P.β
        (corner r i) (corner r q₀) (SpinWave.place n x) (SpinWave.place n y)) atTop (𝓝 z) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have he := River.allowance_zero (expense P r m q) (|z|+1)
  have hu := he.add (tendsto_iff_norm_sub_tendsto_zero.mp hz)
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hv,SpinWave.place_ne hxy,hz.abs.eventually (ge_mem_nhds (lt_add_one |z|))]
    with n hn hh ht
  have ha := plain_error (Rain.shifted h (in_range hn.2.1)) hn.1 hn.2.2 hh i q₀ ht
  rw [fixed] at ha
  rw [← Real.norm_eq_abs] at ha
  rw [← dist_eq_norm] at ha
  simp only [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans (add_le_add ha le_rfl)

end Tide
end Track
end Plaquette
