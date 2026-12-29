module

public import Plaquette.MolPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform concentration of both orientations, including separate control of the longitudinal difference. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable (J) [Nonempty J]

theorem Range.pieces (h : Range t q w r γ) :
    let m := measure J t q γ
    m (square (liftDiff J)) + m (square (liftDiff J)ᵀ) +
      m (square (axSum J γ)) + m (square (axDiff J)) +
      m (square (away J false w)) + m (square (away J true w)) ≤ width (pop J)^2 := by
  let m := measure J t q γ
  have hl := legal J t q γ
  have hn (A) : 0 ≤ m (square A) := hl.square A
  have he := h.limit J
  unfold drift tilt at he
  simp only [map_add,map_smul,smul_eq_mul] at he
  obtain ⟨a,_,b,_,c,_⟩ := h.costs
  dsimp only
  rw [width_sq (pop_one J)]
  linarith only [he,mul_le_mul_of_nonneg_right a
    (add_nonneg (hn (liftDiff J)) (hn (liftDiff J)ᵀ)),
    mul_le_mul_of_nonneg_right b (hn (axSum J γ)),
    mul_le_mul_of_nonneg_right c (hn (axDiff J)),
    hn (liftDiff J),hn (liftDiff J)ᵀ,hn (axSum J γ),hn (axDiff J),
    hn (away J false w),hn (away J true w)]

theorem Range.tight (h : Range t q w r γ) :
    Concentrated J (measure J t q γ) w γ (width (pop J)) := by
  have hn (A) : 0 ≤ measure J t q γ (square A) := (legal J t q γ).square _
  have h1 := hn (liftDiff J)
  have h2 := hn (liftDiff J)ᵀ
  have h3 := hn (axSum J γ)
  have h4 := hn (axDiff J)
  have h5 := hn (away J false w)
  have h6 := hn (away J true w)
  have hh := h.pieces J
  dsimp only at hh
  refine ⟨?_,?_,?_,?_,fun b => ?_⟩
  all_goals
    apply le_of_sq_le_sq _ (width_nn _)
    rw [rms_sq (legal J t q γ)]
  all_goals first | linarith only [h1,h2,h3,h4,h5,h6,hh] | cases b <;> linarith only [h1,h2,h3,h4,h5,h6,hh]

end Twins
end Crown
end Plaquette
