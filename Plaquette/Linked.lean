module

public import Plaquette.SpinPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expected energy of a single link in the microscopic system.
The residual fields involving a projector have a uniform error. -/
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


variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)
include h

theorem crossing_link (e : E) (he : G.p e ≠ G.q e) :
    μ (G.W e) - G.trialGain e ≤ 72.75 := by
  have hu : μ (G.W e) ≤ 114 := h.cap (reward_cap (G.apart e) he)
  have hl : 165/4 ≤ G.trialGain e := align_cross he
  linarith only [hu,hl]

theorem field_error {g : ℝ} (hc : G.Cold μ (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (i j : I) : |μ (G.up i * (G.site j).P) - μ (G.up i)| ≤ 0.0001 := by
  have ht := h.tail_right (G.site j).Q_proj (G.up i)
  have hs := mul_le_mul ((Real.sqrt_le_sqrt (hc j)).trans_eq
    (Real.sqrt_sq (by positivity : 0 ≤ 200000*g))) (G.site i).z_norm
    (norm_nonneg _) (by positivity)
  have ht' := ht.trans hs
  rw [Rep.Q,mul_sub,mul_one,map_sub,abs_sub_comm] at ht'
  norm_num at hi
  exact ht'.trans (by linarith only [hi])

omit h

def potential (v : Sq κ →ₗ[ℝ] ℝ) (i j : I) :=
  2*jj*v (G.east i * G.east j) - zz*v (G.up i * G.up j) -
    ff*(v (G.up i) + v (G.up j))

include h in
theorem potential_symm (i j : I) : G.potential μ i j = G.potential μ j i := by
  have a := h.tr (G.east i * G.east j)
  have b := h.tr (G.up i * G.up j)
  simp only [east,up,transpose_mul,Rep.x_tr,Rep.z_tr] at a b
  simp only [potential,east,up,a,b,add_comm (μ (G.site i).z)]

include h in
theorem potential_diag (i : I) : 0 ≤ G.potential μ i i + 2*ff*μ (G.up i) := by
  simp only [potential,east,up,Rep.x_x,Rep.z_z,map_smul,smul_eq_mul]
  have hh : 0 ≤ 2*jj - zz := by linarith only [jj_range.1,zz_range.2]
  linarith only [mul_nonneg hh (h.proj_le (G.site i).P_proj).2]


theorem W_same (e : E) (he : G.p e = G.q e) :
    G.W e = spinTerm cc jj zz ff (G.l e).P (G.r e).P
      (G.east (G.left e)) (G.east (G.right e)) (G.north (G.left e)) (G.north (G.right e))
      (G.up (G.left e)) (G.up (G.right e)) := by
  rw [W,east,east]
  unfold p q at *
  rw [he,reward_same]
  rfl

variable [Fintype I] [Nonempty κ]

theorem inside_link {g β : ℝ} (hc : G.Cold (G.avg g β) (200000*g))
    (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) (e : E) (he : G.p e = G.q e) :
    G.avg g β (G.W e) - G.trialGain e ≤
      G.potential (G.avg g β) (G.left e) (G.right e) - jj/4 + 0.001 := by
  have hh := G.law g β
  have hp : G.avg g β ((G.l e).P * (G.r e).P) ≤ 1 := (hh.proj_le (G.P_proj e)).1
  have ht : G.trialGain e = -cc + jj/4 := by
    rw [trialGain,he,align_same]; rfl
  have h₁ := G.field_error hh hc hg hi (G.left e) (G.right e)
  have h₂ := G.field_error hh hc hg hi (G.right e) (G.left e)
  rw [← hh.tr (G.up _ * _),transpose_mul,up,Rep.z_tr,(G.l e).P_proj.symm.eq] at h₂
  have h₃ := (abs_mul ff _).trans_le (mul_le_mul ff_range
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _) (by norm_num))
  rw [G.W_same e he,ht,spinTerm,potential]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,G.equal_east g β]
  unfold l r up at *
  linarith only [(abs_le.mp h₃).1,mul_le_mul_of_nonpos_left hp cc_range.2]

end Net
end Lattice
end Plaquette
