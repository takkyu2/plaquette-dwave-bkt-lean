module

public import Plaquette.LedgerJump
public import Plaquette.ChipFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Time evolution of a simultaneous signed family. The bound at time one holds for the exact exponential. -/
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

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {κ O : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype O] [Fintype E]
  {z : E → O → ℂ} {W : E → O → J → Batch E κ} {maps : E → O → V → Equiv.Perm J}
  {s : V → Seen J} {forbid : V → Finset J} {K X Y : Batch E κ} {a b t r : ℝ}
  {P : ℝ → Batch E κ → ℝ → (V → Seen J) → Prop}

def start (V J : Type) : V → Seen J := fun _ => some ∅

omit [Fintype E] [DecidableEq J] in
theorem initial (h : Rates J p δ H) (hs : Sparse A ends) (hi : Picked A ends T I) :
    chips I ends δ H (start V J) = (2*δ)^I.card := by
  rw [chips,← prod_const]
  refine prod_congr rfl fun e he => ?_
  simp [stake,start,risk,h.thin,hs.pair _ (hi.1 he)]

def Free (P : ℝ → Batch E κ → ℝ → (V → Seen J) → Prop) (K : Batch E κ) (r : ℝ) :=
  ∀ t X b s, P t X b s → ∀ u : ℝ, 0 ≤ u →
    P (t+u) (fun U => exp (u • K U)*X U) (Real.exp (r*u)*b) s

omit [Nonempty κ] in
theorem Rates.flight (h : Rates J p δ H) (hf : ∀ v, (forbid v).card ≤ p)
    (hi : Picked A ends T I) (hd : D ⊆ A)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hz : ∀ e ∈ D, ∑ o, ‖z e o‖*Fintype.card J ≤ C)
    (hw : Stable P D ends forbid maps W c) (hh : Free P K r) :
    Propagate (account P I ends δ H) K (pulses D z W) r (A.card*C*(H+1)*c) := by
  refine ⟨?_,by have := h.tilt;positivity,fun _ _ _ => h.pos_account,?_,
    fun _ _ _ => h.jump hf hi hd hc hC hz hw⟩
  · intro u X
    ext; simp
  intro t X a ha u hu
  obtain ⟨b,s,hb,hx,rfl⟩ := ha
  refine ⟨_,s,mul_nonneg (Real.exp_pos _).le hb,?_,(mul_assoc ..).symm⟩
  have he : exp (u • K)*X = fun U => exp (u • K U)*X U := by
    funext U
    rw [Pi.mul_apply]
    erw [batch_exp]
    rfl
  erw [he]
  exact hh _ _ _ _ hx u hu

end Beads
end Plaquette
