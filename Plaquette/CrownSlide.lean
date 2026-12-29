module

public import Plaquette.CrownDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The trace derivative on a free interval and a split mean value bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K U V B T : Sq κ} {s z : ℝ}

def slide (K B U : Sq κ) (s t : ℝ) :=
  (waitFor K t * B * waitFor K (s-t) * U).trace

theorem slide_deriv (K B U : Sq κ) (s t : ℝ) :
    HasDerivAt (slide K B U s) (slide K (lie K B) U s t) t := by
  have hd := ((hasDerivAt_exp_smul_const K t).mul_const B).fun_mul
    ((hasDerivAt_exp_smul_const' K (s-t)).scomp t ((hasDerivAt_id' t).const_sub s))
  have he : HasDerivAt (fun t => waitFor K t * B * waitFor K (s-t))
      (waitFor K t * lie K B * waitFor K (s-t)) t := by
    simpa only [waitFor,lie,Function.comp_def,neg_smul,one_smul,sub_eq_add_neg,mul_neg,neg_mul,
      mul_add,add_mul,mul_assoc] using! hd
  exact (traceLinearMap κ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (he.mul_const U)

theorem slide_bound (ha : a ≤ b) (h : ∀ t ∈ Set.Icc a b, |slide K (lie K B) U s t| ≤ z) :
    |slide K B U s b - slide K B U s a| ≤ z * (b-a) := by
  rcases ha.eq_or_lt with rfl|hlt
  · simp
  have hd : Differentiable ℝ (slide K B U s) := fun x =>
    (slide_deriv ..).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope _ hlt hd.continuous.continuousOn hd.differentiableOn
  rw [(slide_deriv ..).deriv] at he
  have hh := h t (Set.Ioo_subset_Icc_self ht)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hlt)] at hh
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hh

variable [Nonempty κ]

theorem Path.offer (h : K.IsSymm) (hu : Path K s U) (hs : s=1)
    (hb : ‖B‖ ≤ a) : |(B*U).trace| ≤ a * (exp K).trace := by
  rcases ((norm_nonneg _).trans hb).eq_or_lt with he|he
  · subst a
    rw [norm_eq_zero.mp (hb.antisymm (norm_nonneg _))];simp
  have hm : ‖a⁻¹ • B‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
    exact (inv_mul_le_iff₀ he).mpr (by simpa)
  have hh := Path.bound h ((Path.mark hm).cat hu) (by linarith)
  rwa [Matrix.smul_mul,trace_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),
    inv_mul_le_iff₀ he] at hh

theorem slide_cap (h : K.IsSymm) (hu : Path K t U) (hs : s+t=1)
    (hb : ‖B‖ ≤ a) (h0 : 0 ≤ x) (h1 : x ≤ s) :
    |slide K B U s x| ≤ a * (exp K).trace := by
  rw [slide,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  exact Path.offer h (((Path.free (sub_nonneg.mpr h1)).cat hu).cat (.free h0))
    (by linarith) hb

end Crown
end Plaquette
