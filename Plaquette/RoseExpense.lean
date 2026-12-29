module

public import Plaquette.RosePin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bound on both rims from the quadratic part of the complex-source budget. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)


def toll (d : ℕ) (Y w : ℝ) := Y^2 * (w*w / length d)

theorem toll_nn (d : ℕ) (Y w : ℝ) : 0 ≤ toll d Y w :=
  mul_nonneg (sq_nonneg _) (div_nonneg (mul_self_nonneg _) (length_pos d).le)

omit [DecidableEq T]

theorem shoot_cost (a : Fin n) (d : ℕ) (A : Pair T) (e : Bool) (D : ℝ) :
    ∑ i : Edge a d × T, (shoot a d A e (i.1.2,i.2))^2 * D^2 =
      ∑ t, 2 * (A e t)^2 * D^2 / area n d := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [Edge,Fintype.card_prod,Nat.cast_mul,shoot,sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,
    Nat.cast_ofNat,Canopy.count]
  have he := area_pos n d
  field_simp

omit [Fintype T] in
theorem price_point (A : Pair T) (e : Bool) (t : T) :
    (A e t)^2 ≤ ∑ i : Part, ‖tint A i.1 t‖^2 := by
  have he := single_le_sum (s:=univ) (f:=fun i : Part => ‖tint A i.1 t‖^2)
    (fun i _ => sq_nonneg _) (mem_univ (e,false))
  simpa only [tint,dye_norm,sq_abs] using he

theorem toll_le {P Y w : ℝ} (h : Size (tint A) P D n d Y w) (e : Bool)
    {u : Line (Edge a d × T)}
    (hu : ∀ i, |u i| ≤ |shoot a d A e (i.1.2,i.2)|) :
    ∑ i, (u i)^2 * D^2 ≤ toll d Y w := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (hu i)) (sq_nonneg D)).trans ?_
  rw [shoot_cost,← Finset.sum_div]
  have hs : ∑ t, 2 * (A e t)^2 * D^2 ≤ 2 * price (tint A) D := by
    rw [price,Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (price_point A e t)
      (by norm_num)) (sq_nonneg _)
  have hl := length_pos d
  have ha := area_pos n d
  refine (div_le_div_of_nonneg_right hs ha.le).trans ?_
  rw [toll,← mul_div_assoc,div_le_div_iff₀ ha hl]
  have hE := h.energy
  rw [← mul_div_assoc,div_le_div_iff₀ ha (by norm_num)] at hE
  linarith only [hE,mul_nonneg (price_nonneg (tint A) D) hl.le]

omit [Fintype T] in
theorem pin_abs (a : Fin n) (A : Pair T) (m e : Bool) (i : Edge a d × T) :
    |pin a d A m e i| ≤ |shoot a d A e (i.1.2,i.2)| := by
  rw [pin]; split <;> simp

omit [Fintype T] in
theorem gap_abs (a : Fin n) (A : Pair T) (e : Bool) (i : Edge a d × T) :
    |gapPin a d A e i| ≤ |shoot a d A e (i.1.2,i.2)| := by
  rcases i with ⟨⟨b,x⟩,t⟩
  cases b <;> simp [gapPin,pin]

end Rose
end Surface
end Plaquette
