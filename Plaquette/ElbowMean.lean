module

public import Plaquette.ElbowError
public import Plaquette.ElbowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The pressure measurement uses precisely sixteen signed marks per cell. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable {w : Winding} {C : Winding → ℝ} {M : Mark n → Winding → ℝ} {α ε z : ℝ}

def average (M : Mark n → Winding → ℝ) (w : Winding) :=
  (∑ p, M p w) / (side n:ℝ)^2

theorem volume (n : ℕ) : 0 < (side n:ℝ)^2 := by unfold side;positivity

theorem mean_bound (h : ∀ p, |M p w| ≤ ε) : |average M w| ≤ 16*ε := by
  rw [average,abs_div,abs_of_pos (volume n),div_le_iff₀ (volume n)]
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun p _ => h p))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,count,Nat.cast_mul,Nat.cast_pow]
  push_cast
  ring

theorem mean_close (h : ∀ p, |M p w - α*(z*offset (F {first l p}) (jump l p) w)| ≤ ε) :
    |average M w - α*(z*moment l F w/(side n:ℝ)^2)| ≤ 16*ε := by
  have hh := mean_bound (M:=fun p w => M p w - α*(z*offset (F {first l p}) (jump l p) w)) (w:=w) h
  simpa only [average,sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc,moment] using hh

def IsPair (w : Winding) := ∃ j, w = twice j

theorem from_parity (hw : ¬IsPair w) : ∃ i, ¬Even (w i) := by
  by_contra! he
  choose j hj using he
  refine hw ⟨j,?_⟩
  ext i
  rw [twice,two_mul]
  exact hj i

structure Readout (l : Form) (F : Family n) (C : Winding → ℝ)
    (M : Mark n → Winding → ℝ) (α z ε : ℝ) : Prop where
  weight : |α| ≤ 1
  normal : C 0 = 1
  closed : ∀ w, |C (twice w) - z*loop (F ∅) (twice w)| ≤ ε
  marked : ∀ w p, |M p (twice w) - α*(z*offset (F {first l p}) (jump l p) (twice w))| ≤ ε
  odd : ∀ w, ¬IsPair w → |C w| ≤ ε ∧ ∀ p, |M p w| ≤ ε

theorem Readout.scale (h : Readout l F C M α z ε) : |z*loop (F ∅) 0| ≤ 1+ε := by
  have hh := h.closed 0
  rw [show twice 0 = 0 by ext;simp [twice],h.normal] at hh
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

end Elbow
end Plaquette
