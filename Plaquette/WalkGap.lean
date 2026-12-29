module

public import Plaquette.ChargePay
public import Plaquette.TraceAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Poincaré estimate by two shift paths and averaging on the full torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def priceMove (f : Face n) (z : Site n) := ∑ x, (f (x+z)-f x)^2

theorem shiftNorm (f : Face n) (z : Site n) : (∑ x, f (x+z)^2) = f ⬝ᵥ f := by
  rw [size_eq]; exact Equiv.sum_comp (Equiv.addRight z) (fun x => f x ^ 2)

theorem axis_price (f : Face n) (i : Bool) (m : ℕ) :
    priceMove f (m • step i) ≤ (m:ℝ)^2 * ((along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ f)) := by
  have hx (x : Site n) : (f (x+m • step i) - f x)^2 ≤
      (m:ℝ)*∑ k ∈ range m, (along n i *ᵥ f) (x+k • step i) ^ 2 := by
    have ht := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ))
      (fun k => (along n i *ᵥ f) (x+k • step i))
    have he := sum_range_sub (fun k => f (x+k • step i)) m
    simp only [add_smul,one_smul,← add_assoc,zero_smul,add_zero] at he
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,along_at] at ht
    rw [← he]
    simpa only [along_at,nsmul_eq_mul] using ht
  refine (sum_le_sum (s:=univ) fun x _ => hx x).trans_eq ?_
  rw [← Finset.mul_sum,sum_comm]
  simp only [shiftNorm,sum_const,card_range,nsmul_eq_mul]
  ring

theorem add_price (f : Face n) (z w : Site n) :
    priceMove f (z+w) ≤ 2*priceMove f z + 2*priceMove f w := by
  have ht := Equiv.sum_comp (Equiv.addRight z) (fun x => (f (x+w)-f x)^2)
  change (∑ x, (f (x+z+w)-f (x+z))^2) = _ at ht
  unfold priceMove
  rw [← ht,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← add_assoc]; linarith [sq_nonneg (f x+f (x+z+w)-2*f (x+z))]

theorem coord_path (z : Site n) :
    z = z.1.val • step false + z.2.val • step true := by
  ext <;> simp [step,nsmul_eq_mul]

theorem price_le (f : Face n) (z : Site n) :
    priceMove f z ≤ 2*(side n:ℝ)^2 * (f ⬝ᵥ (lap n *ᵥ f)) := by
  have h (i : Bool) (c : Coord n) : priceMove f (c.val • step i) ≤
      (side n:ℝ)^2 * ((along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ f)) :=
    (axis_price f i c.val).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast c.val_lt.le) _) (size_pos _))
  rw [coord_path z,dirichlet,Fintype.sum_bool]
  linarith [add_price f (z.1.val • step false) (z.2.val • step true),
    h false z.1,h true z.2]

theorem average_price (f : Face n) (hf : ∑ x, f x = 0) :
    (∑ z, priceMove f z) = (side n:ℝ)^2 * (2*(f ⬝ᵥ f)) := by
  have he (x : Site n) : ∑ z, f (x+z) = 0 := (Equiv.sum_comp (Equiv.addLeft x) f).trans hf
  unfold priceMove
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,shiftNorm,← size_eq]
  have h₀ : (∑ z, ∑ x, 2*f (x+z)*f x) = 0 := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,← Finset.mul_sum,he,mul_zero,zero_mul,sum_const_zero]
  rw [h₀,sub_zero,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]
  ring

theorem poincare (f : Face n) (hf : ∑ x, f x = 0) :
    f ⬝ᵥ f ≤ (side n:ℝ)^2*(f ⬝ᵥ (lap n *ᵥ f)) := by
  have ht := sum_le_sum (s:=univ) fun z _ => price_le f z
  rw [average_price f hf,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (side n:ℝ)^2 by unfold side; positivity)
  linarith only [ht]

end Height
end Plaquette
