module

public import Plaquette.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing the jumps costs a constant times the number of edges. The constant does not contain the number of labels or the insertion cutoff. -/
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

variable {O : Type} [Fintype O] {z : E → O → ℂ} {W : E → O → J → M}
  {maps : E → O → V → Equiv.Perm J}

def pulses (D : Finset E) (z : E → O → ℂ) (W : E → O → J → M) :=
  ∑ e ∈ D, ∑ o, ∑ j, z e o • W e o j

def Stable (P : ℝ → M → ℝ → (V → Seen J) → Prop) (D : Finset E)
    (ends : E → Finset V) (forbid : V → Finset J) (maps : E → O → V → Equiv.Perm J)
    (W : E → O → J → M) (c : ℝ) : Prop :=
  ∀ t X b s, P t X b s → ∀ e ∈ D, ∀ o j, P t (W e o j * X) (c*b)
    (reload forbid (maps e o) (ends e) s j)

theorem Rates.jump (h : Rates J p δ H) (hf : ∀ v, (forbid v).card ≤ p)
    (hi : Picked A ends T I) (hd : D ⊆ A)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hz : ∀ e ∈ D, ∑ o, ‖z e o‖*Fintype.card J ≤ C)
    (hw : Stable P D ends forbid maps W c) (hx : account P I ends δ H t X a) :
    Spent (account P I ends δ H t) (pulses D z W * X) ((A.card*C*(H+1)*c)*a) := by
  have ha := h.pos_account hx
  have hh := h.tilt
  obtain ⟨b,s,hb,hx,rfl⟩ := hx
  rw [pulses,sum_mul]
  refine Spent.many' (w:=fun _ => C*(H+1)*c*(b*chips I ends δ H s)) (fun e he => ?_) ?_
  · rw [sum_mul]
    refine Spent.many' (w:=fun o => (‖z e o‖*Fintype.card J)*(H+1)*c*(b*chips I ends δ H s))
      (fun o _ => h.advance hf hi (hd he) _ hb hc (hw _ _ _ _ hx e he o)) ?_
    rw [← sum_mul,← sum_mul,← sum_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hz e he) (by positivity)) hc) ha
  simp only [sum_const,nsmul_eq_mul,mul_assoc]
  have hnn := h.chips_nn I ends s
  gcongr

end Beads
end Plaquette
