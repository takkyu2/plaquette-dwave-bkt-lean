module

public import Plaquette.WeightedTime
public import Plaquette.EnergyTime
public import Plaquette.Infrared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Comparison with the corrected moment in the original electronic ensemble. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)


theorem positions_channels (p : Piece n d 64) :
    pinpoint (positions n d 64 p.1 p.2) = (network hd hn).channels p := by
  funext q i
  change modeOp q (p.1,p.2,i) =
    (install (modesOf p) (negative p.1)).atSite (act1 (if negative p.1 then !q else q) i)
  rw [install_act]
  cases h : negative p.1 <;> cases q <;> rfl

theorem combined_form (g β : ℝ) (N : ℕ) (f : Grid n d → ℝ) :
    responseQ hd hn g β N f = formOf ((network hd hn).averaged g β N) (squareWeight 64 f) := by
  rw [responseQ,expanded_readings]
  simp only [positions_channels hd hn]
  rfl

theorem combine_moments (f : Grid n d → ℝ) :
    mix (squareWeight 64 f) (network hd hn).east = mix f moment := by
  rw [mix,mix,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [moment,smul_smul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [squareWeight,Nat.cast_ofNat,show f x / 64 = f x * (1/64:ℝ) by ring]
  rfl

theorem uncorrected_price (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hN : 10^20 ≤ N) (hβ : 80*N+4176 ≤ β) (f : Grid n d → ℝ) :
    |responseQ hd hn g β N f - timePair (generator n d 64 g) β N (mix f moment) (mix f moment)| ≤
      Time.mass f ^ 2 * (5/10^9) := by
  have he := combine_uniform
    ((network hd hn).averaged_error hg (by norm_num at hi ⊢; exact hi) hN hβ)
    (squareWeight 64 f)
  rw [mass_square (by norm_num : 0 < 64),← mix_time,combine_moments,network_ham,timePair_plus] at he
  rw [combined_form]
  exact he

def probes (g : ℝ) (f : Grid n d → ℝ) := mix f (localTest hd hn g)

theorem probes_tr (g : ℝ) (f : Grid n d → ℝ) :
    (probes hd hn g f)ᵀ = probes hd hn g f := mix_tr f (localTest_tr hd hn g)

theorem response_price (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hN : 10^20 ≤ N) (hβ : 80*N+4176 ≤ β) {f : Grid n d → ℝ} (hf : Time.mass f ≤ 2) :
    |responseQ hd hn g β N f -
      timePair (generator n d 64 g) β N (probes hd hn g f) (probes hd hn g f)| ≤ 1/10^7 := by
  let X := probes hd hn g f
  let Y := mix f moment
  have hx : ‖X‖ ≤ 2 := (mix_cap f (test_cap hd hn hg hi)).trans (by linarith)
  have hy : ‖Y‖ ≤ 1 := (mix_cap f moment_norm).trans (by linarith)
  have hz : ‖X-Y‖ ≤ 140000*g := (mix_diff f (test_norm hd hn hg)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hf hg])
  have hu := uncorrected_price hd hn hg hi hN hβ f
  have ha : Time.mass f ^ 2 ≤ 4 := (pow_le_pow_left₀ (by unfold Time.mass; positivity) hf 2).trans (by norm_num)
  have he : |timePair (generator n d 64 g) β N X X - timePair (generator n d 64 g) β N Y Y|
      ≤ 140000*g*2 + 1*(140000*g) :=
    mean_stable (by omega) _ _ (fun i j => pair_diff (generator_sym hd hn g) (lag_pos _ _)
      (by linarith [lag_lt i j]) hz hz hy hx)
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ (timePair (generator n d 64 g) β N Y Y) _).trans
    ((add_le_add hu he).trans ?_)
  norm_num at hi
  linarith only [hi,ha]


end Crystal
end Plaquette
