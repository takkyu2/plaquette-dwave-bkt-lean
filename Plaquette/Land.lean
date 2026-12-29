module

public import Plaquette.Flight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From the single-site comparisons to the terminal trace loss at all matching edges. -/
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

def Endpoint (P : ℝ → Batch E κ → ℝ → (V → Seen J) → Prop) (I : Finset E)
    (ends : E → Finset V) (U : Finset V) (δ H B L : ℝ) : Prop :=
  ∀ Y b s, 0 ≤ b → P 1 Y b s → ∃ (d : ℂ) (f : Finset E → V → ℂ),
    ‖d‖ ≤ b*L ∧ Restrained I ends U f s δ H B ∧
    ∀ W ⊆ I, (Y W).trace = (∏ v ∈ U, f W v) * d

omit [Fintype E] [DecidableEq J] [DecidableEq κ] [Nonempty κ] in
theorem Rates.land (h : Rates J p δ H) (hs : Sparse A ends)
    (hi : Picked A ends T I) (hb : 1 ≤ B) (_hL : 0 ≤ L)
    (he : Endpoint P I ends (sites A ends \ T) δ H B L)
    (hy : account P I ends δ H 1 Y a) :
    ‖mob (fun U => (Y U).trace) I‖ ≤ a * (L*((2*B)^2)^A.card) := by
  obtain ⟨b,s,hn,hY,rfl⟩ := hy
  obtain ⟨d,f,hd,hf,hw⟩ := he _ _ _ hn hY
  rw [mob_congr hw,mob_mul,norm_mul]
  have hy' : ∀ e ∈ I, ends e ⊆ sites A ends \ T :=
    fun e he _ hv => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,hi.1 he,hv⟩,disjoint_left.mp (hi.2.1 _ he) hv⟩
  have hl := hf.collect h (by linarith) hy' (fun e he => hs.pair _ (hi.1 he))
    (fun _ he _ hg => hi.separate hs he hg)
  have hp := pow_le_pow_right₀ (by linarith : 1 ≤ 2*B)
    ((card_le_card sdiff_subset).trans (sites_card hs) :
      (sites A ends \ T).card ≤ 2 * A.card)
  rw [pow_mul] at hp
  have hn' := h.chips_nn I ends s
  refine (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hp hn')) hd
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Rates.run (h : Rates J p δ H) (hf : ∀ v, (forbid v).card ≤ p)
    (hs : Sparse A ends) (hi : Picked A ends T I) (hd : D ⊆ A)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hz : ∀ e ∈ D, ∑ o, ‖z e o‖*Fintype.card J ≤ C)
    (hw : Stable P D ends forbid maps W c) (hh : Free P K r)
    (hb : 1 ≤ B) (hL : 0 ≤ L)
    (he : Endpoint P I ends (sites A ends \ T) δ H B L)
    (ha : 0 ≤ a) (hx : P 0 X a (start V J)) :
    ‖mob (fun U => (exp (K U + pulses D z W U)*X U).trace) I‖ ≤
      Real.exp (r+A.card*C*(H+1)*c) * (a*(2*δ)^I.card) * (L*((2*B)^2)^A.card) := by
  have hi' : account P I ends δ H 0 X (a*(2*δ)^I.card) :=
    ⟨a,start V J,ha,hx,by rw [initial h hs hi]⟩
  exact trace_spent (h.flight hf hi hd hc hC hz hw hh) hi' (by positivity)
    (fun _ _ => h.land hs hi hb hL he)

end Beads
end Plaquette
