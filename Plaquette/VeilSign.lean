module

public import Plaquette.ProbeReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The sign character on a set of coarse links sees exactly the odd support in electron units. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

open Veil
def marking (s : Finset (Bond n)) : LinkField n :=
  fun e => if e ∈ s then Real.pi*Complex.I else 0

theorem marking_sign (s : Finset (Bond n)) (e : Bond n) :
    Complex.exp (marking s e) = signField s e := by
  by_cases h : e ∈ s <;> simp [marking,h,tag,signField,Complex.exp_pi_mul_I]

theorem marking_back (s : Finset (Bond n)) (e : Bond n) :
    Complex.exp (-marking s e) = signField s e := by
  rw [Complex.exp_neg,marking_sign]
  unfold signField tag
  split <;> simp

theorem gen_sign {κ : Type} (A : Sq κ) (T : Bond n → Sq κ) (s : Finset (Bond n)) (v : LinkField n) :
    gen A T 1 (marking s + v) = gen A T (signField s) v := by
  simp only [gen,Pi.one_apply,one_mul,Pi.add_apply,neg_add,Complex.exp_add,marking_sign,marking_back]

theorem mark_char (s : Finset (Bond n)) (j : Current n) :
    Complex.exp (phase j (marking s)) = char (stains j) s := by
  rw [phase,Complex.exp_sum,char,parity,Complex.ofReal_prod]
  rw [← prod_subset (subset_univ s) (by intro e _ he; simp [marking,he])]
  refine prod_congr rfl fun e he => ?_
  rw [mul_comm,Complex.exp_int_mul,marking_sign,signField,tag,ite_eq_left he,Complex.ofReal_neg,
    Complex.ofReal_one]
  by_cases hh : Even (j e)
  · simp [hh.neg_one_zpow,tag,hh]
  simp [(Int.not_even_iff_odd.mp hh).neg_one_zpow,tag,hh]

variable (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (n : ℕ) (β : ℝ)
    (B : Sq (RealIndex n r m))

theorem spectrum (v : LinkField n) :
    Spectrum (fun s => twin c none β B (marking s + v))
      (fun j => Complex.exp (phase j v) * (coeff c none β B j:ℂ)) := by
  have hk : valid (Mode n (Square.Orb r m)) none := by intro j h;contradiction
  intro s
  refine (electronic c none β hk B (marking s+v)).congr_fun fun j => ?_
  rw [phase_plus,Complex.exp_add,mark_char,mul_assoc]

end Odd
end Plaquette
