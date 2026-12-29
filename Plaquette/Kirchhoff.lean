module

public import Plaquette.BondSeries
public import Plaquette.LinkGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The charge transported out of each cell equals the charge of the insertion. This is an exact support condition for the signed series. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace
open scoped Matrix.Norms.Operator

theorem Laurent.eigen {E : Type} [Fintype E] {F : (E → ℂ) → ℂ} {a : Freq E → ℂ}
    (h : Laurent F a) (d : E → ℂ) (t : ℂ) (k : Freq E)
    (he : ∀ z, t * F (z + d) = F z) (hn : a k ≠ 0) :
    t * Complex.exp (phase k d) = 1 := by
  have hr : Laurent F (fun j => t * Complex.exp (phase j d) * a j) := by
    intro z
    rw [← he z]
    exact ((h (z+d)).mul_left t).congr_fun fun j => by rw [phase_plus,Complex.exp_add]; ring
  have := congrFun (hr.unique h) k
  exact mul_right_cancel₀ hn (this.trans (one_mul _).symm)

variable {n : ℕ}
abbrev Current (n : ℕ) := Freq (Bond n)

def outflow (j : Current n) (f : Site n → ℝ) :=
  ∑ e, (f e.1 - f (tip e)) * (j e : ℝ)

def gradient (f : Site n → ℝ) : LinkField n := fun e => ↑(f (tip e) - f e.1)

theorem phase_gradient (j : Current n) (f : Site n → ℝ) :
    phase j (gradient f) = - (outflow j f : ℂ) := by
  simp only [phase,gradient,outflow,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_intCast,← sum_neg_distrib,← neg_mul,neg_sub]

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def coeff (B : RealOp P n k) := current (localGen c k β n) (edgeGen c k β) B

theorem electronic (hk : valid (Mode n P) k) (B : RealOp P n k) :
    Laurent (linkTrace (localGen c k β n) (edgeGen c k β) B 1)
      (fun j => coeff c k β B j) := by
  let := sector_nonempty hk
  exact link_series _ _ _

theorem conservation (hk : valid (Mode n P) k) (B : RealOp P n k) (j : Current n)
    (hj : coeff c k β B j ≠ 0) (f : Site n → ℝ) {p : ℝ} (hs : Shift (q P k f) B p) :
    outflow j f = p := by
  have hu := (electronic c k β hk B).eigen (gradient f) (Complex.exp p) j
    (fun z => by
      have ht := chg_trace (q P k f) 1 (exp (gen (localGen c k β n)
        (edgeGen c k β) 1 z) * liftR B)
      rw [chg_mul,chg_exp,chg_gen 1 c k β f 1 z (z + gradient f)
        (fun e _ => by simp [gradient]),hs.chg_eq,Matrix.mul_smul,trace_smul,smul_eq_mul,
          one_mul] at ht
      exact ht)
    (by exact_mod_cast hj)
  rw [phase_gradient,← Complex.exp_add,← sub_eq_add_neg,← Complex.ofReal_sub,
    ← Complex.ofReal_exp,← Complex.ofReal_one,Complex.ofReal_inj,
    Real.exp_eq_one_iff,sub_eq_zero] at hu
  exact hu.symm

end Harmonic
end Plaquette
