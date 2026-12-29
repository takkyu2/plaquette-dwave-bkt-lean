module

public import Plaquette.MolPulsePart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single normalized trace for each activated edge subset, including all scalar missing events. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

def normConst (κ : Type) [Fintype κ] (x : ℝ) (n : ℕ) : ℂ :=
  (Fintype.card κ:ℂ)⁻¹ * ((Circle.I x 0:ℂ)^n)⁻¹

def imageZ (F : V → ℕ → Tag J) (A : Finset V) (D : Finset E) (w : V → ℂ) (z : E → ℂ) :=
  (exp (field P G S L w z A D) * insertions P L F A).trace

def packed (F : V → ℕ → Tag J) (D : Finset E) (z : E → ℂ) :=
  imageZ P G S L F (G.support D) D 1 z * normConst (Fock ρ) (P.linkX O) D.card

def surround (F : V → ℕ → Tag J) (B : Finset E) (z : E → ℂ) (D : Finset E) (w : V → ℂ) :=
  imageZ P G S L F (G.support B) D w z *
    (∏ e ∈ B \ D, Circle.lamp (P.linkX O) (2*z e)) *
    normConst (Fock ρ) (P.linkX O) B.card

omit [DecidableEq E] in
theorem neutral_exp (x : ℝ) (z : E → ℂ) (K : Finset E) (X : CM κ) :
    exp (X + neutral x z K κ) = (∏ e ∈ K, Circle.lamp x (2*z e)) • exp X := by
  rw [neutral,← sum_smul,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    scalar_exp,Matrix.mul_smul,mul_one,Complex.exp_sum]
  rfl

omit [DecidableEq O] in
theorem surround_trace (F : V → ℕ → Tag J) (B : Finset E) (z : E → ℂ)
    (D : Finset E) (w : V → ℂ) :
    surround P G S L F B z D w =
      (exp (field P G S L w z (G.support B) D + neutral (P.linkX O) z (B \ D) (Fock ρ)) *
        insertions P L F (G.support B)).trace * normConst (Fock ρ) (P.linkX O) B.card := by
  rw [neutral_exp,Matrix.smul_mul,trace_smul,smul_eq_mul,surround,imageZ,mul_comm _ (∏ _ ∈ _, _)]

theorem normConst_bound (κ : Type) [Fintype κ] [Nonempty κ] {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Fintype.card κ * ‖normConst κ x n‖ ≤ 1 := by
  have hi := Circle.center hx
  rw [normConst,norm_mul,norm_inv,norm_natCast,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Circle.I x 0),← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hi)

variable {P}
omit [DecidableEq O] in
theorem Regular.linkX_nn (hP : Regular P J O δ R σ) : 0 ≤ P.linkX O := by
  have hj := (rates P.l).scale
  have hx := hP.lower
  have he : 0 ≤ (rates P.l).J := by linarith [hj.1]
  unfold Tuning.linkX
  positivity

end Cellar.Wire
end Mol
end Plaquette
