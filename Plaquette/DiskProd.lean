module

public import Plaquette.BellTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Multiplication of two finite corrections with their constant terms kept separate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


def lift (f : ℤ → ℝ) (m : ℤ) := point m + f m
def touch (n : ℕ) (f g : ℤ → ℝ) (m : ℤ) := g m + con n f g m
def advance (n : ℕ) (f : ℤ → ℝ) (u : ℝ) (g : ℤ → ℝ) (m : ℤ) := f m + u * touch n f g m

theorem Small.lift (hf : Small n f) : Small n (lift f) := (point_small _).plus hf
theorem Small.touch (hf : Small n f) (hg : Small i g) : Small (n+i) (touch n f g) :=
  (hg.raise (Nat.le_add_left _ _)).plus (hf.con hg)
theorem Small.advance (hf : Small n f) (hg : Small i g) (u : ℝ) :
    Small (n+i) (advance n f u g) :=
  (hf.raise (Nat.le_add_right _ _)).plus ((hf.touch hg).scale u)

theorem price_touch (hd : 0 ≤ d) (n : ℕ) (f : ℤ → ℝ) (hg : Small i g) :
    price d (n+i) (touch n f g) ≤ (1 + price d n f)*price d i g := by
  unfold touch
  refine (price_add ..).trans ?_
  rw [hg.price_eq (Nat.le_add_left i n) d,add_mul,one_mul]
  exact add_le_add le_rfl (price_con hd n hg f)

theorem price_advance (hd : 0 ≤ d) (hf : Small n f) (u : ℝ) (hg : Small i g) :
    price d (n+i) (advance n f u g) ≤
      price d n f + |u| * ((1+price d n f)*price d i g) := by
  unfold advance
  refine (price_add ..).trans ?_
  rw [hf.price_eq (Nat.le_add_right n i) d,price_scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (price_touch hd n f hg) (abs_nonneg u))

theorem con_lift (n : ℕ) (f g : ℤ → ℝ) :
    con n (lift f) g = touch n f g := by
  funext k
  simp only [con,lift,add_mul,sum_add_distrib]
  exact congrArg (· + con n f g k) (congrFun (con_point n g) k)

theorem price_lift (d : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    price d n (lift f) ≤ 1 + price d n f :=
  (price_add ..).trans_eq (by rw [price_point])

theorem advance_apply (hf : Small n f) (hg : Small i g) (u : ℝ) (F : ℤ → ℝ) :
    con (n+i) (lift (advance n f u g)) F =
      con n (lift f) (fun k => F k + u*con i g F k) := by
  have he : lift (advance n f u g) = fun k => lift f k + u*con n (lift f) g k := by
    funext k
    rw [con_lift,lift,advance,lift,add_assoc]
  rw [he]
  funext k
  have h₀ := congrFun (con_raise hf.lift (Nat.le_add_right n i) F) k
  have h₁ := congrFun (con_assoc n hg (lift f) F) k
  simp only [con] at h₀ h₁ ⊢
  simp only [add_mul,mul_add,mul_assoc u,sum_add_distrib,← mul_sum,h₀,h₁]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Theta
end Plaquette
