module

public import Plaquette.CableEndgame
public import Plaquette.MarkPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The cost per marked vertex may depend on the size of the cell. Choose the fraction of marked vertices only after this size has been fixed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

def need (ε c : ℝ) := (min 1 (ε / (32*c)))^64

theorem need_pos (he : 0 < ε) (hc : 0 < c) : 0 < need ε c := by unfold need;positivity

theorem adjustable (he : 0 < ε) (hC : ε ≤ C) (L : ℝ) :
    ∃ k : ℕ, 64 ≤ k ∧ L ≤ 2^k ∧ ∃ R > (1:ℝ), 2/R ≤ (ε/C)^k := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ)<2)
  refine ⟨max 64 m,le_max_left ..,hm.le.trans
    (pow_le_pow_right₀ (by norm_num) (le_max_right ..)),?_⟩
  have hp := he.trans_le hC
  have h : 0 < (ε/C)^(max 64 m) := by positivity
  refine ⟨2/(ε/C)^(max 64 m)+2,by linarith [show 0 < 2/(ε/C)^(max 64 m) by positivity],?_⟩
  rw [div_le_iff₀ (by positivity),mul_add,mul_div_cancel₀ _ h.ne']
  linarith

theorem mark_thin {m n l : ℕ} (hc : 0 < c) (he : 0 < ε) (hL : 0 ≤ L) (hk : L ≤ 2^k)
    (hn : k*n ≤ m) (hm : m ≤ 64*l) :
    c^m * L^n * need ε c ^ l ≤ (ε/16)^m := by
  have hh : L^n ≤ 2^m := (pow_le_pow_left₀ hL hk n).trans (by rw [← pow_mul];exact pow_le_pow_right₀ (by norm_num) hn)
  have hi : need ε c ^ l ≤ (ε/(32*c))^m := by
    rw [need,← pow_mul]
    exact (pow_le_pow_of_le_one (by positivity) (min_le_left ..) hm).trans
      (pow_le_pow_left₀ (by positivity) (min_le_right ..) _)
  have := need_pos he hc
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hi (by positivity)
    (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1; field_simp;ring

theorem mark_large {m n : ℕ} (hn : m ≤ k*n) (h : 0 < δ)
    (hc : δ ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (δ/C)^k) :
    (2/R)^n * C^m ≤ δ^m := by
  have hC := h.trans_le hc
  have hp : (2/R)^n ≤ (δ/C)^m := by
    apply (pow_le_pow_left₀ (by positivity) hd n).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hC).mpr hc) hn
  apply (mul_le_mul_of_nonneg_right hp (pow_nonneg hC.le m)).trans
  rw [← mul_pow,div_mul_cancel₀ _ hC.ne']

end Beads
end Plaquette
