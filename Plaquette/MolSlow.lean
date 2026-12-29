module

public import Plaquette.MolTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The commutator of a collective spin tends to zero in thermal norm, with all times allowed. -/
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

variable [Nonempty J]

theorem advance_duo (h : Range t q w r γ) (hx : Simple U) :
    Rate (measure J t q γ) (delay (pop J))
      (spinLie (pop J) U (square (liftDiff J) + square (liftDiff J)ᵀ)) 72 := by
  have hl := legal J t q γ
  have hu : Blend J (liftDiff J) 3 := by
    simpa only [show (2:ℝ)+1=3 by norm_num,liftDiff] using
      Blend.minus (simple_up J false).twice (simple_up J true).blend
  have ht := h.tight J
  rw [spinLie,lie_add,smul_add]
  exact (Rate.plus hl (advance_square hl hx hu ht.lift ht.reverse)
    (advance_square hl hx hu.tr ht.reverse (by rw [transpose_transpose];exact ht.lift))).mono
    (by norm_num) (delay_nn J)

theorem advance_sum (h : Range t q w r γ) (hx : Simple U) :
    Rate (measure J t q γ) (delay (pop J)) (spinLie (pop J) U (square (axSum J γ))) 36 := by
  have ha : Blend J ((2*γ) • (1:Double J)) 1 := by
    refine Simple.blend ⟨false, (2*γ) • (1:Sq Bool),?_,?_⟩
    · rw [norm_smul,norm_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [h.inside]
    rw [group_scale,group,mean_one,map_one]
  have hu : Blend J (axSum J γ) 3 := by
    simpa only [show (1:ℝ)+1+1=3 by norm_num,axSum] using
      Blend.minus ((simple_axis J false).blend.plus (simple_axis J true).blend) ha
  refine advance_square (legal ..) hx hu (h.tight J).sum ?_
  rw [axSum,transpose_sub,transpose_add,group_tr,group_tr,axial_tr,transpose_smul,transpose_one]
  exact (h.tight J).sum

theorem advance_diff (h : Range t q w r γ) (hx : Simple U) :
    Rate (measure J t q γ) (delay (pop J)) (spinLie (pop J) U (square (axDiff J))) 36 := by
  have hu : Blend J (axDiff J) 3 := by
    simpa only [show (2:ℝ)+1=3 by norm_num,axDiff] using
      Blend.minus (simple_axis J false).twice (simple_axis J true).blend
  refine advance_square (legal ..) hx hu (h.tight J).diff ?_
  rw [axDiff,transpose_sub,group_tr,group_tr,axial_tr]
  exact (h.tight J).diff

omit [Nonempty J] in
theorem commute_tilt (h : Simple U) (t : ℝ) (q : Mix) (γ : ℝ) :
    lie (oven J t q γ) U = spinLie (pop J) U (tilt J t q γ) := by
  rw [oven_shift,lie_scale,lie_flip,lie_sub,lie_smul,lie_add,lie_eq_zero (h.central false),
    lie_eq_zero (h.central true),add_zero,smul_zero,zero_sub,neg_neg,spinLie]

theorem Range.slow (h : Range t q w r γ) (hx : Simple U) :
    Rate (measure J t q γ) (delay (pop J)) (lie (oven J t q γ) U) velocity := by
  have hl := legal J t q γ
  obtain ⟨a,b,c,d,e,f⟩ := h.costs
  have ha := (advance_duo h hx).scale (show |transverseCost t q| ≤ 400 by rw [abs_le];constructor <;> linarith)
  have hb := (advance_sum h hx).scale (show |totalCost t q| ≤ 400 by rw [abs_le];constructor <;> linarith)
  have hc := (advance_diff h hx).scale (show |staggerCost t q| ≤ 400 by rw [abs_le];constructor <;> linarith)
  rw [commute_tilt hx,tilt,spin_plus,spin_plus,spin_scale,spin_scale,spin_scale]
  exact (Rate.plus hl (Rate.plus hl ha hb) hc).mono (by norm_num [velocity]) (delay_nn J)

theorem Range.moves (h : Range t q w r γ)
    (d : ℕ) (he : 0 < ε) (hh : delay (pop J) ≤ ε^(2^d)) :
    Moves (oven J t q γ) ((gapTime d + ε)*velocity) := by
  intro s v B U hb hu hv hs
  apply travel (oven_sym ..) hu hv hs (h.slow hb).op velocity_pos d he
  rw [lie_tr,(oven_sym J t q γ).eq,← neg_one_smul ℝ,rms_scale,abs_neg,abs_one,one_mul]
  exact (h.slow hb.tr).th.trans (mul_le_mul_of_nonneg_left hh velocity_pos.le)

theorem moving (he : 0 < ε) :
    ∃ m₀ : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], m₀ ≤ pop J →
      ∀ ⦃t q w r γ⦄, Range t q w r γ → Moves (oven J t q γ) ε := by
  obtain ⟨m₀,hh⟩ := eventually_atTop.1 (move_filter he)
  refine ⟨m₀,?_⟩
  intro J _ _ _ hj t q w r γ h s v B U hb hu hv hs
  obtain ⟨d,u,h0,h1,h2⟩ := hh _ hj
  exact (h.moves d h0 h1 hb hu hv hs).trans
    (mul_le_mul_of_nonneg_right h2 (exp_trace_pos (oven_sym ..)).le)

end Twins
end Crown
end Plaquette
