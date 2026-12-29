module

public import Plaquette.PointPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Equal allocation and its exact cost, including all the dummy destinations. -/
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

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


def share (X : Label n) := (X.card:ℂ)⁻¹
def quota (q : Label n → ℝ) (X : Label n) (_ : Site n) := ‖share X‖*q X

theorem share_value (X : Label n) : ‖share X‖ = (X.card:ℝ)⁻¹ := by
  simp [share]

theorem total_share (hx : X.Nonempty) (M : ℝ) :
    ∑ _o ∈ X, ‖share X‖*M = M := by
  have hp : (X.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hx).ne'
  rw [sum_const,nsmul_eq_mul,share_value,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

def average (X : Label n) (v : Site n → Packet n) :=
  ∑ o ∈ X, share X • v o

theorem average_fund (ht : tiles j X ≤ 1) (v : Label n → Site n → Packet n) :
    ∑ o, funded j (fun X o => share X • v X o) X o = average X (v X) := by
  simp [funded,valid,ht,average]

theorem average_const (hx : X.Nonempty) (P : Packet n) :
    average X (fun _ => P) = P := by
  have hp : (X.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hx).ne'
  rw [average,sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,share,mul_inv_cancel₀ hp,one_smul]

theorem average_sub (X : Label n) (u v : Site n → Packet n) :
    average X (fun x => u x-v x) = average X u-average X v := by
  simp [average,smul_sub,sum_sub_distrib]

theorem good_average {v : Site n → Packet n} (hx : X.Nonempty)
    (a : ∀ o ∈ X, Good s h j X (v o) M) :
    Good s h j X (average X v) M :=
  (Good.sum (m:=fun _ => ‖share X‖*M) (fun o ho => (a o ho).scale (share X))).mono
    (total_share hx M).le

theorem Rates.double (a : Rates s h j r F q M) :
    LocalSum j (labels n j) id (paidRate j r id (disburse q (funded j (quota q)))) (2*M) := by
  have he (X : Label n) (hx : X ∈ labels n j) :
      disburse q (funded j (quota q)) X = (if tiles j X ≤ 1 then 2 else (1:ℝ))*q X := by
    by_cases ht : tiles j X ≤ 1
    · have hh := total_share (mem_labels.mp hx).1 (q X)
      simp [disburse,funded,valid,ht,quota,hh,two_mul]
    simp [disburse,funded,valid,ht]
  have eqn (X : Label n) (hx : X ∈ labels n j) :
      paidRate j r id (disburse q (funded j (quota q))) X =
      (if tiles j X ≤ 1 then 2 else (1:ℝ))*paidRate j r id q X := by
    rw [paidRate,he X hx,mul_left_comm,paidRate]
  refine (a.pay.scale (show (0:ℝ) ≤ 2 by norm_num)).lower (fun X hx => ?_) (fun X hx => ?_)
  · rw [eqn X hx]; exact mul_nonneg (by split <;> norm_num) (a.pay.nonneg X hx)
  rw [eqn X hx]; exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (a.pay.nonneg X hx)

end Coarse
end Plaquette
