module

public import Plaquette.JadeTriangle
public import Plaquette.PanPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common remote point for close pairs. The effective resistance to it has negligible cost on this scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

theorem distant (hn : 53760000 ≤ n) (hxy : R (x-y) ≤ 13440000) :
    ∃ u, 13440000 ≤ R (x-u) ∧ R (x-u) ≤ 40320000 ∧
      13440000 ≤ R (y-u) ∧ R (y-u) ≤ 40320000 := by
  let u := x+alongX 26880000 n
  have he : R (u-x) = 26880000 := by
    rw [show u-x = alongX 26880000 n - 0 by simp [u]]
    exact fill _ _ hn
  have ht := Height.triangle (x-y) (u-y)
  rw [sub_sub_sub_cancel_right,Height.reverse_dist x u,Height.reverse_dist u y,he] at ht
  have hv := Height.triangle (y-x) (u-x)
  rw [sub_sub_sub_cancel_right,Height.reverse_dist y x,he] at hv
  refine ⟨u,?_⟩
  rw [Height.reverse_dist x u,he]
  omega

theorem gain_tiny (hc : mega^2 ≤ (c:ℝ)) (hk : (c:ℝ) ≤ K) (hd : R (x-y) ≤ 40320000) :
    gain K x y ≤ 101/100 := by
  have hh : Big mega := le_rfl
  have ht : (10:ℝ)^80 ≤ c := by
    convert (pow_le_pow_left₀ (by norm_num) hh.base 2).trans hc using 1;norm_num
  have hs : (R (x-y):ℝ) ≤ 40320000 := by exact_mod_cast hd
  have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+(R (x-y):ℝ))
  have hd' := Height.resistance_upper x y
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_trans
    (Real.exp_bound_div_one_sub_of_interval (x:=1/1000) (by norm_num) (by norm_num)) (by norm_num))
  rw [div_le_iff₀ (by linarith : 0 < 2*K)]
  linarith

end Track
end Plaquette
