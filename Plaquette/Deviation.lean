module

public import Plaquette.NeighborCost
public import Plaquette.HeatGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Subtracting the center of the opposite-polarity bond spectrum in the mixed sum rule. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


theorem missed (s t : Finset I) {e : E} (he : e ∉ G.touch t) :
    G.coCost s t e = 0 := by
  have ht : t ∩ G.ends e = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    have hx := (mem_inter.mp hi).1
    apply he
    rw [in_touch]
    rcases (G.at_end e i).mp (mem_inter.mp hi).2 with rfl|rfl <;> tauto
  rw [G.coCost_local,ht,pole,sum_empty,zero_lie]

theorem tip {s : Finset I} {e : E} (he : ¬(G.left e ∈ s ∧ G.right e ∈ s)) :
    ‖G.pole (s ∩ G.ends e)‖ ≤ 1/2 := by
  have hh : (s ∩ G.ends e).card ≤ 1 := by
    rw [card_le_one]
    simp only [mem_inter,at_end]
    grind
  exact (G.pole_norm _).trans (by linarith only
    [show ((s ∩ G.ends e).card:ℝ) ≤ 1 by exact_mod_cast hh])

variable [Nonempty κ]

theorem W_deviation (e : E) (he : G.p e ≠ G.q e) :
    ‖G.W e - (57:ℝ) • (1:Sq κ)‖ ≤ 57 := by
  let B := G.W e - (57:ℝ) • (1:Sq κ)
  have hb : B.IsSymm := (G.W_sym e).sub (by rw [IsSymm,transpose_smul,transpose_one])
  have hh (x : κ → ℝ) : |x ⬝ᵥ (B *ᵥ x)| ≤ 57 * (x ⬝ᵥ x) := by
    have hu : x ⬝ᵥ (G.W e *ᵥ x) ≤ 114 * (x ⬝ᵥ x) := reward_cap (G.apart e) he x
    rw [show B = _ from rfl,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul]
    exact abs_le.mpr ⟨by linarith only [G.W_form e x],by linarith only [hu]⟩
  refine (Time.change_basis hb B).trans ?_
  rw [fourier_base,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have ht := hh (mode hb i)
  rw [mode_eigen,dotProduct_smul,mode_norm,smul_eq_mul,mul_one,mul_one] at ht
  rw [Real.norm_eq_abs]
  exact ht

theorem across_cost {s t : Finset I} {e : E} (hp : G.p e ≠ G.q e)
    (hs : ¬(G.left e ∈ s ∧ G.right e ∈ s))
    (ht : ¬(G.left e ∈ t ∧ G.right e ∈ t)) :
    ‖G.coCost s t e‖ ≤ 57 := by
  have he := bracket_norm (G.tip ht) (bracket_norm (G.tip hs) (G.W_deviation e hp))
  rw [lie_sub,lie_eq_zero ((Commute.one_right (G.pole (s ∩ G.ends e))).smul_right (57:ℝ)),sub_zero] at he
  rw [G.coCost_local]
  exact he.trans (by norm_num)

end Net
end Lattice
end Plaquette
