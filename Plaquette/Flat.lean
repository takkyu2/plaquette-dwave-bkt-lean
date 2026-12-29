module

public import Plaquette.Twist
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The derivative in a short component vanishes before any absolute values.
The long components are estimated by two successive Cauchy estimates. -/

@[expose] public section
noncomputable section

open Matrix NormedSpace Finset Metric
open scoped Matrix.Norms.Operator

namespace Plaquette
namespace Net

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ) (i : Bool)

theorem flat_patch (x : Site n) (s : Finset (Bond n)) (hs : s.card < side n)
    (a : LinkField n) (z : ℂ) :
    piece (localGen c k β n) (edgeGen c k β) 1 x s (a + z • patch x s (seam i)) =
      piece (localGen c k β n) (edgeGen c k β) 1 x s a := by
  by_cases hx : key s = x
  · obtain ⟨f,hf,ho⟩ := local_seam i x hs
    refine mob_congr fun t ht => ?_
    refine chg_partition (z * (Complex.I / 2)) c k β f _ _ _ ?_
    intro e he
    have hem : e ∈ t ∪ outside x s := by by_contra h; simp [mask,h] at he
    rcases mem_union.mp hem with h | h
    · simp [patch,hx,ht h,hf e (ht h),seam,mul_assoc]
    · have hn : e ∉ s := fun a => disjoint_left.mp (disjoint_out x s) a h
      simp [patch,hn,ho e h]
  · have hz : patch x s (seam i) = 0 := by ext; simp [patch,hx]
    rw [hz,smul_zero,add_zero]

theorem flat_along (x : Site n) (s : Finset (Bond n)) (hs : s.card < side n)
    (a : LinkField n) :
    along (piece (localGen c k β n) (edgeGen c k β) 1 x s) a (patch x s (seam i)) = 0 := by
  have h := (line_deriv (piece_holo (localGen c k β n) (edgeGen c k β) 1 x s)
    a (patch x s (seam i))).deriv
  simp only [flat_patch c k β i x s hs] at h
  exact h.symm.trans (deriv_const _ _)

theorem two_fields (x : Site n) (s : Finset (Bond n)) {z t : ℂ}
    (hz : ‖z‖ ≤ eps n) (ht : ‖t‖ ≤ eps n) (e : Bond n) :
    ‖(t • (seam i : LinkField n) + z • patch x s (seam i) : LinkField n) e‖ ≤ eps n := by
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have hp := (patch_norm x s (seam i) e).trans (seam_norm i e)
  have := eps_pos n
  calc
    _ ≤ eps n * (1/2) + eps n * (1/2) := by gcongr; exact seam_norm i e
    _ = eps n := by ring

variable {k β}

theorem patch_bound (hk : valid (Mode n P) k) (hh : control c n k β)
    (x : Site n) (s : Finset (Bond n)) {t : ℂ} (ht : ‖t‖ ≤ eps n) :
    ‖along (piece (localGen c k β n) (edgeGen c k β) 1 x s)
      (t • seam i) (patch x s (seam i))‖ ≤
      (96 * (1/2 : ℝ)^side n * Z k (H c n) β / eps n) * mass x s := by
  have hz := Z_pos c hk β
  have hp := eps_pos n
  have hm := mass_pos x s
  rcases lt_or_ge s.card (side n) with hs|hs
  · rw [flat_along c k β i x s hs,norm_zero]
    positivity
  let := sector_nonempty hk
  let p := piece (localGen c k β n) (edgeGen c k β) 1 x s
  let f (z : ℂ) := p (t • seam i + z • patch x s (seam i))
  have ha : Differentiable ℂ p := piece_holo _ _ _ _ _
  have hf : Differentiable ℂ f :=
    ha.comp (((differentiable_id (𝕜 := ℂ) (E := ℂ)).smul_const
      (patch x s (seam i))).const_add _)
  rw [← (line_deriv ha (t • seam i) (patch x s (seam i))).deriv,div_mul_eq_mul_div]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp hf.diffContOnCl
  intro z h
  rw [mem_sphere, dist_zero_right] at h
  have he := piece_bound (physical_symm c k β n) hh Bound.one x s (two_fields i x s h.le ht) hs
  rw [physical_gen,mul_right_comm] at he
  exact he

theorem deriv_phaseZ (n : ℕ) (k : Option ℕ) (β : ℝ) (t : ℂ) :
    deriv (phaseZ c n k β i) t = ∑ x : Site n, ∑ s ∈ roots x,
      along (piece (localGen c k β n) (edgeGen c k β) 1 x s)
        (t • seam i) (patch x s (seam i)) := by
  rw [← along_group]
  have h := ((allTrace_holo (localGen c k β n) (edgeGen c k β))
    (t • seam i)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const (seam i))
  rw [one_smul] at h
  exact h.deriv

theorem deriv_bound (hk : valid (Mode n P) k) (hh : control c n k β)
    {t : ℂ} (ht : ‖t‖ ≤ eps n) :
    ‖deriv (phaseZ c n k β i) t‖ ≤
      (side n : ℝ)^2 * (96 * (1/2 : ℝ)^side n * Z k (H c n) β / eps n) := by
  rw [deriv_phaseZ]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => root_bound x _
    (fun s _ => patch_bound c i hk hh x s ht))).trans_eq ?_)
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]

theorem second_bound (hk : valid (Mode n P) k) (hh : control c n k β) :
    ‖deriv (deriv (phaseZ c n k β i)) 0‖ ≤
      (side n : ℝ)^2 * (96 * (1/2 : ℝ)^side n * Z k (H c n) β / eps n) / eps n := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (eps_pos n)
    (phaseZ_holo c n k β i).deriv.diffContOnCl
  intro t h
  rw [mem_sphere,dist_zero_right] at h
  exact deriv_bound c i hk hh h.le

end Net
end Plaquette
