module

public import Plaquette.BellPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Count each undirected intercell bond twice in the family of all stars. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


def lateral (x : Grid n d) : Fin n × Bool → Grid n d
  | (a,false) => step a x
  | (a,true) => previous a x

theorem lateral_ne (x : Grid n d) (i : Fin n × Bool) : x ≠ lateral x i := by
  rcases i with ⟨a,_|_⟩
  · exact (step_ne a x).symm
  · intro h
    exact step_ne a x ((congrArg (step a) h).trans (step_previous _ _))

theorem lateral_inj (hd : 0 < d) (x : Grid n d) : Function.Injective (lateral x) := by
  rintro ⟨a,_|_⟩ ⟨b,_|_⟩ h <;> simp only [lateral] at h
  · rw [axis_injective x h]
  · exact False.elim (no_two hd a b x (by rw [h,step_previous]))
  · exact False.elim (no_two hd b a x (by rw [← h,step_previous]))
  · have he : step a (previous a x) = step b (previous a x) := by
      rw [step_previous,h,step_previous]
    rw [axis_injective (previous a x) he]

theorem sum_forward (a : Fin n) (f : Grid n d → ℝ) :
    ∑ x, f (step a x) = ∑ x, f x := Equiv.sum_comp (advance a d) f

theorem sum_stars (B : Grid n d → Grid n d → ℝ)
    (hs : ∀ x y, x ≠ y → B x y = B y x) (hc : ∀ x, ∑ i, B x (lateral x i) ≤ 1) :
    2*(∑ a, ∑ x, B x (step a x)) ≤ volume n d := by
  have he (a : Fin n) : (∑ x, B x (previous a x)) = ∑ x, B x (step a x) := by
    rw [← sum_forward a (fun x => B x (previous a x))]
    exact sum_congr rfl fun x _ => by rw [previous_step,hs _ _ (step_ne _ _)]
  have ht := sum_le_sum (s := univ) fun x _ => hc x
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,lateral,sum_const,nsmul_eq_mul,
    card_univ,mul_one] at ht
  rw [sum_comm] at ht
  simp only [sum_add_distrib,he] at ht
  rw [two_mul]
  exact ht

variable {κ : Type} [Fintype κ] [DecidableEq κ] (G : Net κ (Piece n d 64) (Strut n d 64))
    {μ : Sq κ →ₗ[ℝ] ℝ} (hk : Law μ)

def bonds (μ : Sq κ →ₗ[ℝ] ℝ) (x y : Grid n d) (i : Fin 64) :=
  μ (bell (G.site (x,i)) (G.site (y,i))) - 1

include hk in
theorem stars_price (hd : 0 < d) :
    (∑ a, ∑ x, ∑ i, bonds G μ x (step a x) i) ≤ 32 * volume n d := by
  have hh (i : Fin 64) : 2 * (∑ a, ∑ x, bonds G μ x (step a x) i) ≤ volume n d := by
    refine sum_stars (fun x y => bonds G μ x y i) ?_ ?_
    · intro x y h
      rw [bonds,bonds,bell_rev (G.outside (show (x,i) ≠ (y,i) from
        fun he => h (congrArg Prod.fst he)))]
    · intro x
      have he := bell_star hk G (x,i) (fun a => (lateral x a,i))
        (fun _ _ e => lateral_inj hd x (congrArg Prod.fst e))
        (fun a e => lateral_ne x a (congrArg Prod.fst e))
      rw [show (∑ a, bonds G μ x (lateral x a) i) =
        (∑ a, μ (bell (G.site (x,i)) (G.site (lateral x a,i)))) -
          (Fintype.card (Fin n × Bool):ℝ) by
          simp only [bonds,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ]]
      linarith only [he]
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  linarith only [ht]

end Crystal
end Plaquette
