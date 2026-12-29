module

public import Plaquette.MolSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exchangeable labels within each orientation. A word without repeated labels can use any sites in each group. -/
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
theorem average_run (h : Run (oven J t q γ) r γ l s X F k a)
    (hp : l ≤ p) (hu : Path (oven J t q γ) u U) (hf : Fixed ∅ U) (hs : s+u=1) :
    ∃ V Y, Motion (oven J t q γ) l s V Y ∧ Line J r γ l Y k a ∧
      |(X*U).trace - (V*U).trace| ≤ l*(p*(2/pop J))*(exp (oven J t q γ)).trace := by
  induction h generalizing U u with
  | start => exact ⟨1,1,.start,.start,by simp⟩
  | @free l s z X F k a h hz ih =>
    obtain ⟨V,Y,hv,hy,hh⟩ := ih hp ((Path.free hz).cat hu)
      ((wait_fixed _ _ _ _ _).mul hf) (by linarith)
    exact ⟨_,_,hv.free hz,hy,by rwa [Matrix.mul_assoc,Matrix.mul_assoc]⟩
  | @mark l s X F k a i h hi A ih =>
    rcases i with ⟨c,i⟩
    have hb := A.simple J c
    have hℓ : l ≤ p := by omega
    obtain ⟨V,Y,hv,hy,hh⟩ := ih hℓ ((Path.mark hb.norm).cat hu)
      ((Fixed.grouped _ _ _).mul hf) (by linarith)
    have ht := sample_move (oven_sym ..) c hi (fixed_run h) (hf.weaken (empty_subset _))
      h.path hu hs A (h.card.trans_le hℓ)
    refine ⟨_,_,hv.mark hb,hy.mark c A,?_⟩
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at hh
    exact (abs_sub_le _ _ _).trans ((add_le_add ht hh).trans_eq (by push_cast;ring))


theorem estimate_run (h : Run (oven J t q γ) r γ l 1 X F k a)
    (ht : Range t q w r γ) (hp : l ≤ p) (hr : Regular J p ε) :
    |X.trace / (exp (oven J t q γ)).trace - filterCharge k a| ≤ 3*l*ε := by
  obtain ⟨V,Y,hv,hy,hh⟩ := average_run h hp (Path.mark (U:=1) (by simp)) (Fixed.one _) (by norm_num)
  rw [mul_one,mul_one] at hh
  have hz := exp_trace_pos (oven_sym J t q γ)
  have hf : |X.trace / (exp (oven J t q γ)).trace - V.trace / (exp (oven J t q γ)).trace|
      ≤ l*(p*(2/pop J)) := by
    rw [← sub_div,abs_div,abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr hh
  refine (abs_sub_le _ _ _).trans ((add_le_add hf (hr.sample ht hp hv hy)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hr.2.1 (Nat.cast_nonneg (α:=ℝ) l)]

def Adequate (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) (ε : ℝ) :=
  ∀ ⦃t q w r γ⦄, Range t q w r γ →
    ∀ ⦃l X F k a⦄, Run (oven J t q γ) r γ l 1 X F k a → l ≤ p →
      |X.trace / (exp (oven J t q γ)).trace - filterCharge k a| ≤ ε

theorem adequate_after (p : ℕ) (he : 0 < ε) :
    ∃ m : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      m ≤ pop J → Adequate J p ε := by
  obtain ⟨m,hh⟩ := regular_after p (show 0 < ε/(3*p+1) by positivity)
  refine ⟨m,?_⟩
  intro J _ _ _ hm t q w r γ ht l X F k a h hp
  refine (estimate_run h ht hp (hh J hm)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (3:ℝ)*p+1)]
  nlinarith [show (l:ℝ) ≤ p by exact_mod_cast hp]

end Twins
end Crown
end Plaquette
