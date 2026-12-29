module

public import Plaquette.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A different edge has at least one unpaired endpoint. Bounding
its high component locally avoids multiplying the error by a second volume. -/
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


variable {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ}

def Cold (μ : Sq κ →ₗ[ℝ] ℝ) (u : ℝ) := ∀ i, μ (G.site i).Q ≤ u^2

theorem pair_cold (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (e : E) :
    Real.sqrt (μ (1-G.P e)) ≤ 2*u := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [G.q_pair h e,hc (G.left e),hc (G.right e),sq_nonneg u]⟩

theorem cap_SY (f e : E) : ‖lie (G.S f) (G.Y e)‖ ≤ 32000 :=
  (G.S_comm _ _).trans (by linarith only [G.Y_norm e])

theorem diagonal_term (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (e : E) :
    |μ (lie (G.S e) (G.Y e)) + μ (G.W e)| ≤ 128000*u := by
  have ht := h.tail_replace (G.P_proj e) (lie (G.S e) (G.Y e))
  rw [G.PST,map_neg,sub_neg_eq_add] at ht
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e)
    (by norm_num : (0:ℝ) ≤ 2)) (G.cap_SY _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem from_end {f : E} {i : I} (hi : i ∈ G.ends f) : (G.site i).P * G.X f = 0 := by
  rcases (G.at_end f i).mp hi with rfl|rfl
  · exact G.X_left f
  · exact G.X_right f

theorem off_term {f e : E} (he : f ≠ e) :
    ∃ i, (G.site i).P * lie (G.S f) (G.Y e) * (G.site i).P = 0 := by
  obtain ⟨i,hi,hj⟩ := G.lone he
  refine ⟨i,?_⟩
  let P := (G.site i).P
  have h0 : P * G.X f = 0 := G.from_end hi
  have h1 := congrArg Matrix.transpose h0
  rw [transpose_mul,(G.site i).P_proj.symm.eq,transpose_zero] at h1
  have h2 : P * G.S f * P = 0 := by
    rw [S,mul_sub,h0,sub_mul,Matrix.mul_assoc P _ P,h1,mul_zero,zero_mul,sub_zero]
  have h3 : Commute P (G.Y e) := G.on_Y e i hj _
  change P * _ * P = _
  rw [lie,mul_sub,sub_mul,← Matrix.mul_assoc P (G.S _),Matrix.mul_assoc _ (G.Y _) P,
    h3.symm.eq,← Matrix.mul_assoc _ P,h2,zero_mul,← Matrix.mul_assoc P (G.Y _),h3.eq,
    Matrix.mul_assoc (G.Y _),Matrix.mul_assoc (G.Y _),h2,mul_zero,sub_self]

theorem off_bound (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) {f e : E} (he : f ≠ e) :
    |μ (lie (G.S f) (G.Y e))| ≤ 64000*u := by
  obtain ⟨i,hi⟩ := G.off_term he
  have ht := h.tail_miss (G.site i).P_proj hi
  have hx : Real.sqrt (μ (G.site i).Q) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc i⟩
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
    (G.cap_SY _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring))

variable [DecidableEq E]

theorem second_bound_each (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (e : E) :
    |μ (G.V e) + μ (G.W e)| ≤ 10000000*u := by
  let d := G.touch (G.ends e)
  have he : e ∈ d := by simp [d]
  have hl : ((d.erase e).card:ℝ) ≤ 140 := by
    have ht := G.touch_cap (G.ends e)
    rw [G.ends_card] at ht
    exact_mod_cast (card_erase_le.trans ht)
  rw [V,(G.on_Y e).local_sum,map_sum,← add_sum_erase d _ he,add_right_comm]
  apply (abs_add_le _ _).trans
  refine (add_le_add (G.diagonal_term h hu hc e) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun f hf => G.off_bound h hu hc (mem_erase.mp hf).1))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hu,mul_le_mul_of_nonneg_right hl hu]

theorem second_bound (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) :
    |μ G.second + μ G.gain| ≤ (Fintype.card E : ℝ) * (10000000*u) := by
  rw [second,gain,map_sum,map_sum,← sum_add_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using (abs_sum_le_sum_abs
    (fun e => μ (G.V e) + μ (G.W e)) univ).trans (sum_le_sum fun e _ =>
      G.second_bound_each h hu hc e)

end Net
end Lattice
end Plaquette
