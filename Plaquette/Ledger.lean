module

public import Plaquette.ChipPool
public import Plaquette.WalkEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Propagation of the total matching weight through one choice of an edge, an exchange term and its label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {B H : ℝ} {p : ℕ}

variable {M : Type} [NormedRing M] [NormedAlgebra ℂ M]
  {s : V → Seen J} {forbid : V → Finset J} {π₀ : V → Equiv.Perm J}
  {X Y : M} {a b t r : ℝ} {P : ℝ → M → ℝ → (V → Seen J) → Prop}

def account (P : ℝ → M → ℝ → (V → Seen J) → Prop) (I : Finset E) (ends : E → Finset V)
    (δ H t : ℝ) (X : M) (a : ℝ) :=
  ∃ b s, 0 ≤ b ∧ P t X b s ∧ a = b * chips I ends δ H s

variable (h : Rates J p δ H)
include h

omit [DecidableEq E] [DecidableEq V] [DecidableEq J] [NormedAlgebra ℂ M] [NormedRing M] in
theorem Rates.pos_account (hx : account P I ends δ H t X a) : 0 ≤ a := by
  obtain ⟨b,s,hb,_,rfl⟩ := hx
  exact mul_nonneg hb (h.chips_nn ..)

theorem Rates.advance (hf : ∀ v, (forbid v).card ≤ p) (hi : Picked A ends T I)
    {e : E} (he : e ∈ A) {W : J → M} (z : ℂ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : ∀ j, P t (W j * X) (c*b) (reload forbid π₀ (ends e) s j)) :
    Spent (account P I ends δ H t) ((∑ j, z • W j)*X)
      ((‖z‖*Fintype.card J)*(H+1)*c*(b*chips I ends δ H s)) := by
  rw [sum_mul]
  simp_rw [smul_mul_assoc]
  let u (j : J) := chips I ends δ H (reload forbid π₀ (ends e) s j)
  refine Spent.many' (w:=fun j => ‖z‖*(c*b*u j)) (fun j _ =>
    (given (mul_nonneg (mul_nonneg hc hb) (h.chips_nn ..)) ⟨_,_,mul_nonneg hc hb,hw j,rfl⟩).scale z) ?_
  rw [← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.pay hf hi he π₀ s)
    (mul_nonneg hc hb)) (norm_nonneg z)).trans_eq ?_
  ring

end Beads
end Plaquette
