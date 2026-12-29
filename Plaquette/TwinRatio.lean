module

public import Plaquette.TwinZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The actual electronic zero-winding sector can be used as a common positive normalization. Its lower bound and the two ratio tails are uniform in the volume. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096
variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem center_bound (hk : valid (Mode n P) k) (hβ : 0 ≤ β) :
    least (bare c β) ≤ emptyW c k β n 0 := by
  have h := projected c k β hk (1:RealOp P n k)
  let u := Real.exp (32*Real.pi*bare c β)*Z k (H c n) β
  let l := least (bare c β) * Z k (H c n) β
  have he (x : AnglesR) : ‖twin c k β (1:RealOp P n k) (traceField (angles (irot x))) -
      ↑u‖ ≤ u-l := by
    let t : AnglesR := fun i => 2*x i
    have hu : twin c k β (1:RealOp P n k) (traceField (inR t)) =
        (↑(baseZ c n k β t/2):ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re,baseZ_eq c n k β hk]; ring
      exact zero_imaginary (localGen_symm c k β n) (edgeGen c k β) t
    rw [angles_irot,hu,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hh := real_cover c n k β hk hβ t
    have hl := real_floor c n k β hk hβ t
    unfold u l
    constructor <;> linarith
  rw [emptyW,joint,le_div_iff₀ (Z_pos c hk β)]
  exact h.floor he

theorem center_pos (hk : valid (Mode n P) k) (hβ : 0 ≤ β) :
    0 < emptyW c k β n 0 :=
  (Real.exp_pos _).trans_le (center_bound c k β hk hβ)

def scalePrice (p : ℝ) := grant p / least p

def closedRatio (n : ℕ) (m : Winding) :=
  emptyW c k β n m / emptyW c k β n 0

def pairRatio (u w : Fin 4 → P) (x y : Site n) (m : Winding) :=
  pairW c k β u w x y m / emptyW c k β n 0

theorem to_ratio (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    {m : Winding} {a : ℝ} (ha : |a| ≤ grant (bare c β) * Real.exp (-2*size m)) :
    |a / emptyW c k β n 0| ≤ scalePrice (bare c β) * Real.exp (-2*size m) := by
  rw [abs_div,abs_of_pos (center_pos c k β hk hβ),scalePrice,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right ha (center_pos c k β hk hβ).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (grant_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _) (center_bound c k β hk hβ))

theorem closed_ratio_tail (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (m : Winding) :
    |closedRatio c k β n m| ≤ scalePrice (bare c β) * Real.exp (-2*size m) :=
  to_ratio c k β hk hβ (empty_tail c k β hk hβ m)

theorem pair_ratio_tail (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) (m : Winding) :
    |pairRatio c k β u w x y m| ≤ scalePrice (bare c β) * Real.exp (-2*size m) :=
  to_ratio c k β hk hβ (pair_tail c k β hk hβ u w x y m)

end Harmonic
end Plaquette
