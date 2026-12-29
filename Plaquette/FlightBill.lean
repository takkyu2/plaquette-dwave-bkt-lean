module

public import Plaquette.FlightCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All costs in the matching estimate, allowing a different constant per marked vertex. -/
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

theorem total_bill (C c B r L a δ : ℝ) (n m p k : ℕ) :
    Real.exp (m*r+n*C*(B^256+1)*c) * (a^m*(2*δ)^k) * (L*((2*B^p)^2)^n) =
      runFee C c B p ^ n * (Real.exp r * a)^m * (2*δ)^k * L := by
  rw [show (n:ℝ)*C*(B^256+1)*c = n*(C*(B^256+1)*c) by ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,runFee,jumpFee]
  rw [show (4:ℝ) = 2^2 by norm_num]
  simp only [mul_pow,← pow_mul]
  ring

theorem Rates.bill (h : Rates J p δ (B^256)) (hf : ∀ v, (forbid v).card ≤ p)
    (hs : Sparse A ends) (hi : Picked A ends T I) (hd : D ⊆ A)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hz : ∀ e ∈ D, ∑ o, ‖z e o‖*Fintype.card J ≤ C)
    (hw : Stable P D ends forbid maps W c) (hh : Free P K (T.card*r))
    (hb : 1 < B) (hL : 0 ≤ L)
    (he : Endpoint P I ends (sites A ends \ T) δ (B^256) (B^p) L)
    (ha : 0 ≤ a) (hx : P 0 X (a^T.card) (start V J))
    {u : ℂ} {F : Finset E → ℂ} (hu : L*‖u‖ ≤ 1)
    (hv : ∀ U ⊆ I, F U = (exp (K U + pulses D z W U)*X U).trace * u) :
    ‖mob F I‖ ≤ runFee C c B p ^ A.card * (Real.exp r * a)^T.card * (2*δ)^I.card := by
  rw [mob_congr hv,mob_mul,norm_mul]
  have ht := h.run hf hs hi hd hc hC hz hw hh (one_le_pow₀ hb.le) hL he (by positivity) hx
  rw [total_bill] at ht
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
  rw [mul_assoc _ L]
  have := h.pos
  have := run_pos hb C c p
  exact mul_le_of_le_one_right (by positivity) hu

end Beads
end Plaquette
