module

public import Plaquette.LowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A pointwise estimate at all orders through ten and the mass of one column. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {j : ℕ} {M : ℝ} {p : ℝ → ℝ}

theorem Smooth.site (hp : Smooth p j M) (hr : spanR j ≤ side n)
    {is : List Bool} (hk : is.length ≤ 10) (f : Face n) (o : Site n) :
    ((spanR j:ℝ)^2)^(is.length+1) * (derivs is (kernel n p *ᵥ f) o)^2 ≤
    400*9^is.length*M^2*(f ⬝ᵥ f) := by
  have h := mul_le_mul_of_nonneg_left
    (trace_site (derivs is (kernel n p *ᵥ f)) o hr)
    (show 0 ≤ ((spanR j:ℝ)^2)^is.length by positivity)
  have ha := hp.energy (is:=is) (by omega) f
  have hb := hp.energy (is:=true::is) (by simp; omega) f
  have hc := hp.energy (is:=false::is) (by simp; omega) f
  have hd := hp.energy (is:=true::false::is) (by simp; omega) f
  simp only [List.length_cons,deriv_step,pow_succ _ is.length,pow_succ _ (is.length+1)] at hb hc hd ⊢
  linarith only [h,ha,hb,hc,hd]

def dot (x : Site n) : Face n := Pi.single x 1

theorem dot_eq (x : Site n) (f : Face n) : dot x ⬝ᵥ f = f x := by simp [dot,Pi.single_apply,dotProduct]

theorem self_eval (A : Op n) (hA : A.IsSymm) (x : Site n) :
    (A *ᵥ (A *ᵥ dot x)) x = (A *ᵥ dot x) ⬝ᵥ (A *ᵥ dot x) := by
  rw [← dot_eq x (A *ᵥ (A *ᵥ dot x)),dotProduct_mulVec,← mulVec_transpose,hA.eq]

theorem Smooth.delta (hp : Smooth p j M) (hr : spanR j ≤ side n) (x : Site n) :
    (spanR j:ℝ)^2 * ((kernel n p *ᵥ dot x) ⬝ᵥ (kernel n p *ᵥ dot x)) ≤ 400*M^2 := by
  let f := kernel n p *ᵥ dot x
  have he := hp.site hr (is:=[]) (by decide) f x
  have h₀ : (kernel n p *ᵥ f) x = f ⬝ᵥ f := self_eval _ (kernel_symm ..) _
  rw [List.length_nil,deriv_nil,h₀,zero_add,pow_one,pow_zero,mul_one,sq (f ⬝ᵥ f),
    ← mul_assoc] at he
  rcases (size_pos f).eq_or_lt with h|h
  · change _*(f ⬝ᵥ f) ≤ _
    rw [← h,mul_zero]; positivity
  exact le_of_mul_le_mul_right he h
end Height
end Plaquette
