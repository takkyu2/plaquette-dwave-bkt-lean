module

public import Plaquette.HopWords
public import Plaquette.Regroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The grading survives time ordering. Real signed word weights give real Laurent coefficients. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {I J E : Type} [Fintype E]

def wordFreq (p : I → Freq E) (w : Words I) : Freq E := ∑ i, p (w.2 i)

def weighted (A : I → Matrix J J ℝ) (p : I → Freq E) (z : E → ℂ) (i : I) : CM J :=
  Complex.exp (phase (p i) z) • liftR (A i)

variable [Fintype J] [DecidableEq J] (A : I → Matrix J J ℝ) (p : I → Freq E) (z : E → ℂ)

theorem contract_weight {n : ℕ} (w : Fin n → I) :
    contract (weighted A p z) w =
      Complex.exp (phase (∑ i, p (w i)) z) • liftR (contract A w) := by
  induction n with
  | zero => simp [phase,contract]
  | succ n ih =>
    rw [contract,contract,ih,Fin.sum_univ_succ,phase_add,Complex.exp_add,
      liftR_mul,weighted,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem term_weight (w : Words I) :
    term (weighted A p z) w =
      Complex.exp (phase (wordFreq p w) z) • liftR (term A w) := by
  have hr (t : ℝ) (M : Matrix J J ℝ) : liftR (t • M) = t • liftR M := by ext; simp
  rw [term, term, contract_weight,smul_comm,hr,wordFreq]

variable (B : Matrix J J ℝ)
def signed (j : Freq E) : ℝ := ∑' w : {w // wordFreq p w = j}, (term A w.1 * B).trace

theorem weighted_trace [Fintype I] [Nonempty J] :
    Laurent (fun z => (exp (∑ i, weighted A p z i) * liftR B).trace)
      (fun j => signed A p B j) := by
  intro t
  simp only [signed, Complex.ofReal_tsum]
  refine combine_mul (wordFreq p) (fun w => ((term A w * B).trace : ℂ))
    (fun j => Complex.exp (phase j t)) ?_
  have h := ((term_sum (weighted A p t)).mul_right (liftR B)).mapL
    (traceLinearMap J ℂ ℂ).toContinuousLinearMap
  apply h.congr_fun
  intro w
  change _ = (term (weighted A p t) w * liftR B).trace
  rw [term_weight,Matrix.smul_mul,trace_smul,← liftR_mul,liftR_trace,smul_eq_mul]

end Harmonic
end Plaquette
