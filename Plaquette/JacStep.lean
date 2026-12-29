module

public import Plaquette.SchurWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One more lattice coordinate. All three uses of iterated sums are justified by absolute convergence. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I]
def Transforms (A B : Sq I) (c : ℝ) :=
  ∀ x y : V I, ∑' k, wave A x y k = (c:ℂ) * ∑' k, dual B x y k

def Statement (I : Type) [Fintype I] :=
  ∀ A B : Sq I, Nice A → Inverts A B → ∃ c : ℝ, 0 < c ∧ Transforms A B c
omit [Fintype I] in
theorem split_comp (f : ZV (Option I) → ℂ) :
    f ∘ (splitZ I).symm = fun p => f (join p.1 p.2) := by
  funext p
  rw [Function.comp_apply]
  congr 1
  funext i
  cases i <;> rfl

omit [Fintype I] in
theorem split_sum {f : ZV (Option I) → ℂ} (hf : Summable f) :
    ∑' k, f k = ∑' m, ∑' k : ZV I, f (join m k) := by
  let e := (splitZ I).symm
  rw [← e.tsum_eq f]
  have h := e.summable_iff.mpr hf
  rw [show f ∘ e = _ from split_comp f] at h
  have he : (fun c => f (e c)) = _ := split_comp f
  rw [he]
  exact h.tsum_prod

omit [Fintype I] in
theorem swapped {f : ℤ → ZV I → ℂ}
    (hf : Summable fun a : ℤ × ZV I => f a.1 a.2) :
    (∑' m, ∑' k, f m k) = (∑' k, ∑' m, f m k) := by
  let e := Equiv.prodComm (ZV I) ℤ
  have h := e.summable_iff.mpr hf
  exact hf.tsum_prod.symm.trans ((e.tsum_eq _).symm.trans h.tsum_prod)

omit [Fintype I] in
theorem split_swap {f : ZV (Option I) → ℂ} (hf : Summable f) :
    ∑' k, f k = ∑' k : ZV I, ∑' m, f (join m k) :=
  (split_sum hf).trans (swapped (f:=fun m k => f (join m k))
    (by rw [← split_comp f]; exact (splitZ I).symm.summable_iff.mpr hf))

theorem raised (ih : Statement I) : Statement (Option I) := by
  intro A B ha hb
  obtain ⟨c,hc,h⟩ := ih (schur A) (block B) (schur_nice ha) (sub_inverse ha hb)
  refine ⟨constant (center A)*c,mul_pos (normalizer (head_pos ha)) hc,?_⟩
  intro x y
  rw [split_swap (wave_sum ha x y),split_sum (dual_sum (ha.inv hb) x y)]
  simp_rw [single_swap ha]
  rw [tsum_mul_left,← swapped (joint_sum ha x y),Complex.ofReal_mul,mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp_rw [joint,dual_step ha hb]
  rw [tsum_mul_left,tsum_mul_left,h,mul_left_comm]

theorem base : Statement PEmpty := by
  intro A B _ _
  refine ⟨1,zero_lt_one,fun x y => ?_⟩
  simp only [Complex.ofReal_one,one_mul]
  exact tsum_congr fun m => by simp [wave,dual,q,dotProduct]

end Jacobi
end Plaquette
