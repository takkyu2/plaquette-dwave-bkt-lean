module

public import Plaquette.BendCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bonds confined to the excited corner contribute to the linear
term with two high-sector projections and to the quadratic term with one. -/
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


theorem R_pole (s : Finset I) (e : E) : ‖lie (G.R e) (G.pole s)‖ ≤ 96 := by
  rw [(G.on_R e).local_pole]
  exact (bracket_norm (G.R_norm e) (G.shade_norm s e)).trans (by norm_num)

theorem R_double (s t : Finset I) (e : E) : ‖lie (G.pole t) (lie (G.R e) (G.pole s))‖ ≤ 192 := by
  rw [((G.on_R e).inner_pole s).pole_local]
  exact (bracket_norm (G.shade_norm t e) (G.R_pole s e)).trans (by norm_num)

theorem R_double_Q (s t : Finset I) (e : E) :
    (1-G.P e) * lie (G.pole t) (lie (G.R e) (G.pole s)) * (1-G.P e) = lie (G.pole t) (lie (G.R e) (G.pole s)) := by
  have hh := (Commute.one_left _).sub_left (G.pair_pole e s)
  rw [lie_clip ((Commute.one_left _).sub_left (G.pair_pole e t)),lie_clip' hh,G.RQ]

theorem mixed_R_zero (s t : Finset I) (e : E) :
    G.P e * lie (G.bend t) (lie (G.R e) (G.pole s)) * G.P e = 0 := by
  have hl : G.P e * lie (G.R e) (G.pole s) = 0 := by
    rw [lie,mul_sub,← Matrix.mul_assoc,G.PR,← Matrix.mul_assoc,(G.pair_pole e s).eq,
      Matrix.mul_assoc,G.PR,mul_zero,zero_mul,sub_zero]
  have hr : lie (G.R e) (G.pole s) * G.P e = 0 := by
    rw [lie,sub_mul,Matrix.mul_assoc,(G.pair_pole e s).symm.eq,← Matrix.mul_assoc,G.RP,
      Matrix.mul_assoc,G.RP,zero_mul,mul_zero,sub_zero]
  rw [lie,mul_sub,sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hr,mul_zero,mul_zero,
    ← Matrix.mul_assoc (G.P e) (lie _ _),hl,zero_mul,zero_mul,sub_zero]

variable [DecidableEq E] {s t : Finset I} {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ}

theorem first_part (h : Law μ) (hc : G.Cold μ u) (hs : s.card ≤ 64) :
    |μ (lie (G.pole t) (lie G.remainder (G.pole s)))| ≤ 1800000*u^2 := by
  have ht (e : E) : |μ (lie (G.pole t) (lie (G.R e) (G.pole s)))| ≤ 2*u^2*192 := by
    refine (h.tail_self (G.P_proj e).compl (G.R_double_Q s t e)).trans ?_
    apply mul_le_mul _ (G.R_double s t e) (norm_nonneg _) (by positivity)
    exact (G.q_pair h e).trans ((add_le_add (hc _) (hc _)).trans_eq (two_mul _).symm)
  rw [G.R_sum,lie_last,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ht e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (G.edge_cap hs) (sq_nonneg u),sq_nonneg u]

theorem mixed_part (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (hs : s.card ≤ 64) (ht' : t.card ≤ 64) :
    |μ (lie (G.bend t) (lie G.remainder (G.pole s)))| ≤ 16000000000000*u := by
  have ht (e : E) :
      |μ (lie (G.bend t) (lie (G.R e) (G.pole s)))| ≤ 2*(2*u)*(2*4480000*96) := by
    refine (h.tail_miss (G.P_proj e) (G.mixed_R_zero s t e)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e) (by norm_num))
      (bracket_norm (G.bend_cost ht') (G.R_pole s e)) (norm_nonneg _) (by positivity)
  rw [G.R_sum,lie_last,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ht e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (G.edge_cap hs) hu,hu]

end Net
end Lattice
end Plaquette
