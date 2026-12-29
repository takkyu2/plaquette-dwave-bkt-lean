module

public import Plaquette.MolPulseFrame
public import Plaquette.MolRackHolo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An entire function on the polydisk with a fixed basis of sources. -/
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

omit [DecidableEq O] in
theorem surround_holo [Fintype V] (F : V → ℕ → Tag J) (B : Finset E) (z : E → ℂ) (D : Finset E) :
    Differentiable ℂ (surround P G S L F B z D) := by
  have he := background_holo G S (seated L) P.l P.U P.d P.γ P.lam P.g P.β z (G.support B) D
  exact ((heat_read he (insertions P L F (G.support B))).mul_const _).mul_const _

theorem scalar_price {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (h : |z.re| ≤ 2) :
    ‖Circle.lamp x (2*z)‖ ≤ Real.exp (x*Real.exp 4) := by
  have he := strip_two h
  have hh : ‖Circle.wave (2*z)‖ ≤ Real.exp 4 := by
    rw [Circle.wave,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le ..).trans ((add_le_add he.1 he.2).trans_eq (by ring))
  rw [Circle.lamp,Complex.norm_exp,Complex.re_ofReal_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hh) hx)

theorem lamp_prod_price {x : ℝ} (hx : 0 ≤ x) (hz : band2 z) (B D : Finset E) :
    ‖∏ e ∈ B \ D, Circle.lamp x (2*z e)‖ ≤ Real.exp (x*Real.exp 4) ^ B.card := by
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (card_le_card
    (sdiff_subset : B \ D ⊆ B)))
  induction (B \ D) using Finset.induction_on with
  | empty => simp
  | @insert e K he ih =>
    rw [prod_insert he,card_insert_of_notMem he,pow_succ']
    exact mul_le_mul (scalar_price hx (hz e)) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

end Cellar.Wire
end Mol
end Plaquette
