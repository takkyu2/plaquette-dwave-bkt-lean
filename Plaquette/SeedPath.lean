module

public import Plaquette.InitialShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuous dependence of the starting activities on a moving Gaussian scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}

variable {S : Set ℝ} {t : ℝ → ℝ} {U : ℝ → α → ℂ}
    (ht : ContinuousOn t S) (hp : ∀ x ∈ S, 0 < t x)
include ht hp

theorem key_moves (w : Word n) : Moves S (fun x => mon (key (t x) w)) := by
  unfold key tag
  apply Moves.atom
  apply continuousOn_pi.mpr
  intro i
  simp only [pack,realLetter,curl_smul,imagLetter,Pi.smul_apply,smul_eq_mul]
  have h₁ := (ht.inv₀ fun x hx => (hp x hx).ne').mul
    (continuousOn_const (c:=curl w.1 i))
  have h₂ := ((continuousOn_const (c:=2*Real.pi)).mul ht).mul
    (continuousOn_const (c:=Jacobi.z w.2 i))
  exact (Complex.continuous_ofReal.comp_continuousOn h₁).add
    ((Complex.continuous_ofReal.comp_continuousOn h₂).mul continuousOn_const)

theorem letter_moves (w : Word n) : Moves S (fun x => letter (t x) 0 0 w) := by
  apply (key_moves ht hp w).scale
  have hc := (key_moves ht hp w).action (cook_regular (reg n 0))
  simp only [act_mon,key,cook_eq (reg_symm ..)] at hc
  unfold gasTerm
  refine ContinuousOn.mul ?_ hc
  simp only [bare,edge_zero,zero_div,zero_sub,dotProduct_zero,mul_zero,
    Complex.ofReal_zero,zero_mul,sub_zero]
  apply Complex.continuous_exp.comp_continuousOn
  apply Complex.continuous_ofReal.comp_continuousOn
  exact (continuousOn_const.div ((continuousOn_const (c:=2)).mul (ht.pow 2))
    (fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne'))).neg

theorem feed_walk (H : Contact α) (L : α → Label n) (W : α → Word n)
    (hc : ∀ i ∈ E, ContinuousOn (fun x => U x i) S) :
    Walks S 0 (fun x => feed (t x) 0 0 H L E W (U x)) := by
  intro X _
  unfold feed press
  apply Moves.sum
  intro A ha
  have hb := (mem_zones.mp (mem_filter.mp ha).1).1
  apply (letter_moves ht hp _).scale
  by_cases he : Fits H A
  · simp only [term,he,ite_true]
    exact continuous_prod (fun i hi => hc i (hb hi))
  simp only [term,he,ite_false];exact continuousOn_const

end Seed
end Plaquette
