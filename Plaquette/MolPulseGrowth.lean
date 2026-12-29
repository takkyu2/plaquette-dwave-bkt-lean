module

public import Plaquette.MolPulseHolo
public import Plaquette.MolPulseThin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform radius-independent bound per edge of the padded interpolation. -/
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

def oneCharge (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ) :=
  Real.exp (target J O+1) * stamp J p

def widePrice (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ) (x : ℝ) :=
  oneCharge J O p ^ 2 * Real.exp (x*Real.exp 4)

theorem oneCharge_ge (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ) :
    1 ≤ oneCharge J O p := by
  have ht := target_pos J O
  have ha : (1:ℝ) ≤ Fintype.card (Room J) := by exact_mod_cast Fintype.card_pos (α:=Room J)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num)))

variable [Fintype V] [Nonempty J] {B : Finset E}
omit [DecidableEq E] [DecidableEq O] in
theorem Regular.budget (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ) (hz : band2 z)
    (hD : D ⊆ B) (hw : ∀ v, ‖w v‖ ≤ R) :
    ‖imageZ P G S L F (G.support B) D w z‖ ≤
      Fintype.card (Fock ρ) * (oneCharge J O P.p ^ 2) ^ B.card := by
  have hc := (hP.field_stable S L hz hw (RouteMap.sub (G.contains B) hD)).heat
  have he := cx_mul hc (hP.stamps hf L (G.support B))
  refine (complex_trace _).trans (mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity))
  rw [mul_comm _ (↑(G.support B).card:ℝ),Real.exp_nat_mul,← mul_pow,← pow_mul]
  exact pow_le_pow_right₀ (oneCharge_ge ..) (sites_card (G.sparse B))

omit [DecidableEq O] in
theorem Regular.wide_bound (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ) (hz : band2 z)
    (hD : D ⊆ B) (hw : ∀ v, ‖w v‖ ≤ R) :
    ‖surround P G S L F B z D w‖ ≤ widePrice J O P.p (P.linkX O) ^ B.card := by
  have hv := hP.budget hf G S L hz hD hw
  have hn := normConst_bound (Fock ρ) hP.linkX_nn B.card
  rw [surround,widePrice,mul_pow,norm_mul,norm_mul]
  have hh := lamp_prod_price hP.linkX_nn hz B D
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hv hh (norm_nonneg _)
    ((norm_nonneg _).trans hv)) (norm_nonneg _)).trans ?_
  rw [mul_assoc (↑(Fintype.card (Fock ρ)):ℝ),mul_comm _ (_ * _),mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hn

end Cellar.Wire
end Mol
end Plaquette
