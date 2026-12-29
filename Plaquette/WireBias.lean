module

public import Plaquette.WireGram
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complex number gauges as algebra homomorphisms. Only the real part enters the cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

def twist (X : CM κ) : CM κ →ₐ[ℂ] CM κ := AlgHom.mk'
  { toFun := fun Y => exp X * Y * exp (-X)
    map_zero' := by rw [mul_zero,zero_mul]
    map_one' := by rw [mul_one,cancel]
    map_add' := by intros; rw [mul_add,add_mul]
    map_mul' := by
      intro A B
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (exp (-X)) (exp X),anticancel,one_mul] }
  (by
    intro z A
    change exp X * (z • A) * exp (-X) = _
    rw [Matrix.mul_smul,Matrix.smul_mul];rfl)

theorem twist_eq (A B : CM κ) : twist A B = exp A * B * exp (-A) := rfl

theorem twist_pass (h : Commute C Z) : twist C Z = Z := by
  rw [twist_eq,h.exp_left.eq,Matrix.mul_assoc,cancel,mul_one]

theorem twist_weight (h : C*Z-Z*C = z • Z) :
    twist C Z = Complex.exp z • Z := by
  have hh : SemiconjBy Z (C + z • (1:CM κ)) C := by
    rw [SemiconjBy,mul_add,Matrix.mul_smul,mul_one,← h,add_sub_cancel]
  have he : Z * exp (C + z • (1:CM κ)) = exp C * Z := by
    have ha := (expSeries_hasSum_exp (𝕂:=ℂ) (C + z • (1:CM κ))).mul_left Z
    have hb := (expSeries_hasSum_exp (𝕂:=ℂ) C).mul_right Z
    apply HasSum.unique ha
    refine hb.congr_fun fun n => ?_
    rw [expSeries_apply_eq,expSeries_apply_eq,Matrix.mul_smul,Matrix.smul_mul,
      (hh.pow_right n).eq]
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right C).smul_right z),scalar_exp,
    Matrix.mul_smul,mul_one,Matrix.mul_smul] at he
  rw [twist_eq,← he,Matrix.smul_mul,Matrix.mul_assoc,cancel,mul_one]

def charged (A : Sq κ) (z : ℂ) : Sq κ →ₐ[ℝ] CM κ :=
  ((twist (z • tint κ A)).restrictScalars ℝ).comp (tint κ)

theorem charged_eq (A B : Sq κ) (z : ℂ) :
    charged A z B = twist (z • tint κ A) (tint κ B) := rfl

theorem charged_fixed (h : Commute X Y) (z : ℂ) : charged X z Y = tint κ Y :=
  twist_pass ((h.map (tint κ)).smul_left _)

theorem charged_eigen (h : lie X Y = a • Y) (z : ℂ) :
    charged X z Y = Complex.exp (z*a) • tint κ Y := by
  rw [charged_eq]
  apply twist_weight
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← map_mul,← map_mul,← map_sub]
  change z • tint κ (lie X Y) = _
  rw [h,map_smul,← Complex.coe_smul,smul_smul]

theorem charged_zero (X Y : Sq κ) : charged X 0 Y = tint κ Y := by
  rw [charged_eq,zero_smul,twist_pass (Commute.zero_left _)]

theorem phase_cost [Nonempty κ] (h : X.IsSymm) (z : ℂ) :
    ‖exp (z • tint κ X)‖ ≤ Real.exp (|z.re| *‖X‖) := by
  let R := tint κ X
  let u := (z.im:ℂ)*Complex.I
  have he : (u • R)ᴴ = -(u • R) := by
    simp only [conjTranspose_smul,u,R,tint_adjoint,h.eq,star_mul',Complex.star_def,
      Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul]
  have hi : ‖exp (u • R)‖ ≤ 1 := by
    have hh := gram (exp (u • R))
    rw [← Matrix.exp_conjTranspose,he,anticancel,norm_one] at hh
    nlinarith
  rw [← Complex.re_add_im z,add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl (tint κ X)).smul_left _).smul_right _)]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans
    ((exp_price _).trans (Real.exp_le_exp.mpr ?_)))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Complex.re_add_im]
  exact mul_le_mul_of_nonneg_left (tint_short _) (abs_nonneg _)

theorem charged_cost [Nonempty κ] (h : X.IsSymm) (hz : |z.re| ≤ a) (hx : ‖X‖ ≤ b)
    (Y : Sq κ) : ‖charged X z Y‖ ≤ Real.exp (a*b)*‖Y‖*Real.exp (a*b) := by
  have hu (u : ℂ) (he : |u.re| = |z.re|) : ‖exp (u • tint κ X)‖ ≤ Real.exp (a*b) :=
    (phase_cost h u).trans (Real.exp_le_exp.mpr (mul_le_mul (he.trans_le hz) hx
      (norm_nonneg _) ((abs_nonneg _).trans hz)))
  rw [charged_eq,twist_eq,← neg_smul]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (hu z rfl) (tint_short Y) (norm_nonneg _) (by positivity)))
      (hu (-z) (by simp)) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))

end Wire

end Cellar
end Plaquette
