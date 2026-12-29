module

public import Plaquette.TiltBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scalar, allocation and leftover bounds for the comparison step. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

theorem Good.sub (g : Good s h j X P M) (u : Good s h j X Q N) :
    Good s h j X (P-Q) (M+N) := ⟨g.on.sub u.on,g.cost.sub u.cost⟩

def chargeUp (h : ℝ) := 2+allocCost h

theorem chargeUp_le (h : ℝ) : 3 ≤ chargeUp h := by
  unfold chargeUp; linarith [alloc_one h]

theorem chargeUp_pos (h : ℝ) : 0 < chargeUp h := by linarith [chargeUp_le h]

def uniformBill (h : ℝ) (q w : Label n → ℝ) (X : Label n) :=
  chargeUp h * (q X+w X)

theorem funded_sum {p : Plan n} (hm : 0 ≤ M)
    (ha : ∀ o, valid j X o → Good s h k {o} (p.give X o) (‖share X‖*M)) (hx : X.Nonempty) :
    Good s h k X (∑ o, funded j p.give X o) M := by
  by_cases ht : tiles j X ≤ 1
  · simp [funded,valid,ht]
    exact (Good.sum (m:=fun _ => ‖share X‖*M) (A:=X) (P:=p.give X)
      (fun o ho => (ha o ⟨ht,ho⟩).larger (singleton_subset_iff.mpr ho))).mono (total_share hx M).le
  simp only [funded,valid,ht,false_and,ite_false,sum_const_zero]
  exact (Good.zero ..).mono hm
variable {ρ : ℝ} {q w : Label n → ℝ}
    (c : Setup n s h j k b r ρ) (g : Rates s h j r v.F q M)
    (hd : v.t = 0 ∨ dial j ≤ 1) (a : D.CanLift s h j)
    (u : Rates s (h/2) j r G w N)

include c g hd u

theorem Setup.tilted_fee (D : Background n) (hx : X ∈ labels n j) :
    ‖(D.tilted s h j k v G).cash j X‖ ≤ totalFee j v.t q X + w X := by
  have hu := u.good X hx
  have hn := (c.reference_fee g hd).good X hx
  rw [Plan.cash]
  split
  · by_cases hr : D.remote j X
    · simp only [Background.tilted,hr,ite_true]
      exact ((hn.heat c.wide.scale_lt.le).cost.fixed_value c.pos.le).trans
        (le_add_of_nonneg_right hu.cost.nonneg)
    simp only [Background.tilted,hr,ite_false]
    exact ((hu.heat c.wide.scale_lt.le).cost.fixed_value (by linarith [c.pos])).trans
      (le_add_of_nonneg_left hn.cost.nonneg)
  rw [norm_zero]; exact add_nonneg hn.cost.nonneg hu.cost.nonneg

include a

theorem Setup.tilted_left (hx : X ∈ labels n j) :
    Good s (h/2) k X ((D.tilted s h j k v G).left j k X)
      (uniformBill h (totalFee j v.t q) w X) := by
  have hu := u.good X hx
  have hq := ((c.reference_fee g hd).good X hx).cost.nonneg
  have hr := (funded_sum (p:=D.tilted s h j k v G)
    (mul_nonneg (zero_le_one.trans (alloc_one h)) hq)
    (fun o ho => c.shift_alloc g hd a hx ho G) (mem_labels.mp hx).1)
  have hc := ((Good.unit s (h/2) k X).scale _).mono
    ((mul_one _).le.trans (c.tilted_fee g hd u D hx))
  apply (((hu.heat c.wide.scale_lt.le).sub hc).sub hr).mono
  unfold uniformBill chargeUp
  linarith [hu.cost.nonneg,mul_nonneg (zero_le_one.trans (alloc_one h)) hu.cost.nonneg]

end Coarse
end Plaquette
