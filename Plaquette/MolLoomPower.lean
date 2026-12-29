module

public import Plaquette.MolLoomHeat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insertions and terminal trace in the controlled norm. Two similarity costs are charged to marked vertices only. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

open Plaquette.Mol.Cellar.Wire.Line
variable [Fintype V]
variable {h : Family M} {G : E → Line V J κ}

variable {S : Sq (κ × Bool)} {t : ℝ}

def spent (S : Sq (κ × Bool)) (C : CM κ) := ‖rot S 1 (double κ C)‖

theorem spent_mul (S : Sq (κ × Bool)) (C Z : CM κ) :
    spent S (C*Z) ≤ spent S C * spent S Z := by
  have hh : exp ((-1:ℝ) • S)*exp ((1:ℝ) • S)=1 := by
    rw [neg_smul,← Matrix.exp_add_of_commute _ _ (Commute.refl ((1:ℝ) • S)).neg_left,
      neg_add_cancel,exp_zero]
  unfold spent
  refine le_trans (le_of_eq ?_) (norm_mul_le _ _)
  congr 1
  simp only [rot,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc (exp ((-1:ℝ) • S)) (exp ((1:ℝ) • S)),hh,one_mul]

theorem sNorm (S : Sq (κ × Bool)) (C : CM κ) :
    spent S C ≤ Real.exp (2*‖S‖)*‖C‖ := by
  have he : ‖exp S‖ ≤ Real.exp ‖S‖ := by
    simpa only [one_smul,mul_one] using exponential_cost (X:=S) zero_le_one
  have hf : ‖exp (-S)‖ ≤ Real.exp ‖S‖ := by
    simpa only [one_smul,mul_one,norm_neg] using exponential_cost (X:=-S) zero_le_one
  rw [spent,rot,one_smul,neg_one_smul,two_mul,Real.exp_add]
  exact (product_le (product_le he (double_norm C).le) hf).trans_eq (by ring)

theorem sRev (S : Sq (κ × Bool)) (C : CM κ) :
    ‖C‖ ≤ Real.exp (2*‖S‖)*spent S C := by
  have he : ‖exp S‖ ≤ Real.exp ‖S‖ := by
    simpa only [one_smul,mul_one] using exponential_cost (X:=S) zero_le_one
  have hf : ‖exp (-S)‖ ≤ Real.exp ‖S‖ := by
    simpa only [one_smul,mul_one,norm_neg] using exponential_cost (X:=-S) zero_le_one
  have hh : exp (-S)*exp S=1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl S).neg_left,neg_add_cancel,exp_zero]
  have hv := product_le (product_le hf (le_refl ‖rot S 1 (double κ C)‖)) he
  conv at hv => lhs; arg 1; rw [rot,one_smul,neg_one_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hh,one_mul,
    Matrix.mul_assoc,hh,mul_one]
  rw [double_norm] at hv
  rw [spent,two_mul,Real.exp_add]
  exact hv.trans_eq (by ring)

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem Controlled.propagate (hc : Controlled M A C r S) (ht : 0 ≤ t) :
    spent S (exp (t • C)) ≤ Real.exp (A.card*r*t) := by
  have hv : exp ((-1:ℝ) • S) = (exp ((1:ℝ) • S))⁻¹ := by rw [neg_smul,Matrix.exp_neg]
  rw [spent,double_exp,map_smul,rot,hv,← Matrix.exp_conj _ _ (Matrix.isUnit_exp _),← hv,
    ← rot,rot_scale]
  exact growth hc.gain ht


omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem StableHeat.heat (hc : StableHeat M A C r) :
    ‖exp C‖ ≤ Real.exp ((r+1)*A.card) := by
  obtain ⟨S,hS⟩ := hc
  have ht := hS.propagate zero_le_one
  rw [one_smul,mul_one] at ht
  refine (sRev S _).trans ((mul_le_mul (Real.exp_le_exp.mpr hS.size) ht (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring


open scoped ComplexConjugate in
theorem complex_trace [Nonempty κ] (X : CM κ) : ‖X.trace‖ ≤ Fintype.card κ * ‖X‖ := by
  have hv := matrix_trace_cost (double κ (conj X.trace • X))
  rw [double_norm,norm_smul,RCLike.norm_conj,double_agree,dbl_trace,trace_smul,smul_eq_mul,
    mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ‖X.trace‖^2),Fintype.card_prod,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hv
  rcases (norm_nonneg X.trace).eq_or_lt with ht|ht
  · rw [← ht]; positivity
  apply le_of_mul_le_mul_left _ ht
  linarith

end Wire

end Cellar
end Mol
end Plaquette
