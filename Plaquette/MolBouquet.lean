module

public import Plaquette.MolLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single finite polynomial in the pairing sources for every bounded word. -/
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

theorem Range.reference (h : Range t q w r γ) : Setting t 0 w r γ :=
  ⟨h.toRingPoint,by linarith only [h.cap],le_rfl,by linarith only [h.high]⟩

variable {f : ℕ → Tag J}

theorem bouquet_run (h : Run (oven J t q γ) r γ l 1 X F k a)
    (ht : Range t q w r γ) (hp : l ≤ p)
    (hf : Fresh f p) (hd : Disjoint F (stash f p)) (he : 0 ≤ ε)
    (hm : Adequate J (p+p) ε) :
    |(X * Crown.bouquet p (inkAt f) r).trace / (exp (oven J t q γ)).trace - a| ≤
      12^p*ε := by
  let z := (exp (oven J t q γ)).trace
  have hr : 0 < r := by linarith [ht.radial]
  have hb : r⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hr).mpr (by linarith [ht.radial])
  have hh (j : ℤ) (hj : j ∈ strings p) :
      |r⁻¹^j.natAbs * ((X * Crown.ribbon (inkAt f) j).trace / z) -
          r⁻¹^j.natAbs * filterCharge (k+j) (a*r^j.natAbs)| ≤ 4^p*ε := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r⁻¹^j.natAbs)]
    have ha := (mem_strings _).mp hj
    exact mul_le_mul ((pow_le_pow_left₀ (inv_pos.mpr hr).le hb _).trans
      (pow_le_pow_right₀ (by norm_num) ha))
      (hm ht (h.ribbon hj hf hd) (by omega)) (abs_nonneg _) (by positivity)
  rw [trace_bouquet,← bouquet_exact hr (h.charge.trans (Int.ofNat_le.mpr hp)) a,
    ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,show (12:ℝ)=3*4 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (full_count p)
    (by positivity)) he

theorem sample_after (p : ℕ) (he : 0 < ε) :
    ∃ m : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], m ≤ pop J →
      ∀ ⦃t q w r γ⦄, Range t q w r γ → ∀ ⦃l X F k a⦄, Run (oven J t q γ) r γ l 1 X F k a →
      l ≤ p → ∀ ⦃f⦄, Fresh f p → Disjoint F (stash f p) →
      |(X * bouquet p (inkAt f) r).trace / (exp (oven J t q γ)).trace - a| ≤ ε := by
  obtain ⟨m,hm⟩ := adequate_after (p+p) (show 0 < ε/12^p by positivity)
  refine ⟨m,?_⟩
  intro J _ _ _ hj t q w r γ ht l X F k a h hp f hf hd
  exact (bouquet_run h ht hp hf hd (by positivity) (hm J hj)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end Twins
end Crown
end Plaquette
