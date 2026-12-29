module

public import Plaquette.CellFees
public import Plaquette.MolCellBouquet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Accounting for the high subspace, source norm and exact normalization independently of the population. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

theorem fee_size (hp : 1 ≤ p) : 6*48^p ≤ boxFee^p := by
  rw [show boxFee = (512:ℝ) by rfl]
  have hh := pow_le_pow_right₀ (a:=(6:ℝ)) (by norm_num) hp
  rw [pow_one] at hh
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (48:ℝ)^p)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem fee_close {x y Z d m : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hZ : 1 ≤ Z)
    (hd : 0 < d) (hdz : Z ≤ 3*d) (hm : m ≤ δ)
    (hx : |x-y| ≤ m * 48^p) (hy : |y/Z-a| ≤ δ) :
    |x/d - a*(Z/d)| ≤ boxFee^p * δ := by
  have h1 : δ*(1:ℝ) ≤ δ*Z := mul_le_mul_of_nonneg_left hZ hδ
  have h2 : 1 ≤ (48:ℝ)^p := one_le_pow₀ (by norm_num)
  have hh := hx.trans (mul_le_mul_of_nonneg_right (hm.trans
    (by simpa using h1 : δ ≤ δ*Z)) (by positivity : 0 ≤ (48:ℝ)^p))
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hz : 0 < Z := by linarith
  have hv : |y-a*Z| ≤ δ*Z := by
    rw [show y-a*Z = (y/Z-a)*Z by rw [sub_mul,div_mul_cancel₀ _ hz.ne'],abs_mul,abs_of_pos hz]
    exact mul_le_mul_of_nonneg_right hy hz.le
  refine (abs_sub_le _ _ _).trans ((add_le_add hh hv).trans ?_)
  have hu : δ*Z ≤ δ*(3*d) := mul_le_mul_of_nonneg_left hdz hδ
  have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ δ*Z) h2
  linarith only [h3,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (48:ℝ)^p),
    mul_le_mul_of_nonneg_right (fee_size hp) (by positivity : 0 ≤ δ*d)]

theorem fee_total {x Z d m : ℝ} (hp : 1 ≤ p) (hδ : δ ≤ 1) (hZ : 1 ≤ Z)
    (hd : 0 < d) (hdz : Z ≤ 3*d) (hm : m ≤ δ)
    (hx : |x| ≤ (Z+m) * 48^p) : |x/d| ≤ boxFee^p := by
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hh := mul_le_mul_of_nonneg_right (show Z+m ≤ 6*d by linarith)
    (by positivity : 0 ≤ (48:ℝ)^p)
  exact (hx.trans hh).trans ((le_of_eq (by ring : 6*d*48^p=6*48^p*d)).trans
    (mul_le_mul_of_nonneg_right (fee_size hp) hd.le))

end Cellar
end Mol
end Plaquette
