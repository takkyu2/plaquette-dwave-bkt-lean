module

public import Plaquette.HalfTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential cost of a support. Large isolated labels gain at least one power on the next scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable {a₀ : ℝ}

def charge (j : ℕ) (a₀ : ℝ) (X : Label n) := a₀ ^ (tiles j X-1)
def full (j : ℕ) (a₀ : ℝ) (X : Label n) := a₀ ^ tiles j X

theorem small_charge (h : tiles j X ≤ 1) (a₀ : ℝ) : charge j a₀ X = 1 := by
  rw [charge,Nat.sub_eq_zero_of_le h,pow_zero]

@[simp] theorem single_charge (j : ℕ) (a₀ : ℝ) (o : Site n) :
    charge j a₀ {o} = 1 :=
  small_charge ((tiles_card j _).trans (card_singleton _).le) _

theorem charge_one (j : ℕ) (X : Label n) (ha : 1 ≤ a₀) : 1 ≤ charge j a₀ X :=
  one_le_pow₀ ha
theorem full_one (j : ℕ) (X : Label n) (ha : 1 ≤ a₀) : 1 ≤ full j a₀ X :=
  one_le_pow₀ ha

theorem full_eq (j : ℕ) (a₀ : ℝ) (hx : X.Nonempty) :
    full j a₀ X = a₀ * charge j a₀ X := by
  rw [full,charge,← pow_succ',Nat.sub_add_cancel (tiles_one j hx)]

theorem Wide.large_save (g : Wide n j k b) (h : X ∈ labels n j)
    (ht : 2 ≤ tiles j X) (ha : 1 ≤ a₀) :
    a₀ * charge k a₀ X ≤ charge j a₀ X := by
  have he := g.save h ht
  rw [← full_eq k a₀ (mem_labels.mp h).1]
  exact pow_le_pow_right₀ ha (by omega)

theorem exp_cost {x y : ℕ} (hx : 2*y ≤ x+1) (ha : 9 ≤ a₀) :
    Real.exp x * a₀^y ≤ 3*a₀^x := by
  have hp : 0 < a₀ := by linarith
  have hb : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hv : Real.exp 2 ≤ a₀ := by
    rw [show (2:ℝ)=1+1 from by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hn : x ≤ 1 + (x-y)*2 := by omega
  have he : Real.exp x ≤ Real.exp (1+(↑(x-y:ℕ):ℝ)*2) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hn)
  rw [Real.exp_add,Real.exp_nat_mul] at he
  have hh := he.trans (mul_le_mul hb (pow_le_pow_left₀ (Real.exp_pos _).le hv _)
    (by positivity) (by norm_num))
  exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le y)).trans_eq
    (by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)])

theorem Wide.full_cost (g : Wide n j k b) (h : X ∈ labels n j)
    (ha : 9 ≤ a₀) :
    Real.exp (tiles j X) * full k a₀ X ≤ 3*a₀*charge j a₀ X := by
  rw [mul_assoc,← full_eq j a₀ (mem_labels.mp h).1]
  exact exp_cost (g.control h) ha

end Coarse
end Plaquette
