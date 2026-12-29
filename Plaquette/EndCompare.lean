module

public import Plaquette.OneSector
public import Plaquette.OddVanish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The passage from fixed pair-winding sector estimates to the exact observables, with no cutoff growing with volume. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace PairLimit
open Harmonic



open Flux
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) {β v K : ℝ}

theorem from_center {x y z v L : ℝ} (hv : 0 < v) (hL : 0 < L) (hz : L ≤ z)
    (he : x/z = y) (hy : v/2 < y) : L*(v/2) < x := by
  rw [div_eq_iff (hL.trans_le hz).ne'] at he
  exact (mul_lt_mul_of_pos_left hy hL).trans_le
    ((mul_le_mul_of_nonneg_right hz (by linarith)).trans_eq (by rw [he,mul_comm]))

variable (k : ℕ → Option ℕ)

def empty (n : ℕ) := closedRatio c (k n) β n

theorem response_positive (hk : ∀ n, valid (Mode n P) (k n)) (hβ : 0 < β) (a : Bool)
    (ho : Vanishes (empty (β:=β) c k)) (j : Winding) (hj : j a = 1)
    (hv : 0 < v) (hc : Covers (empty (β:=β) c k) j v) :
    ∀ᶠ n in atTop, least (bare c β)*(v/2) < β * stiffness c n (k n) β a := by
  have h : Envelope (empty (β:=β) c k) (scalePrice (bare c β)) :=
    fun n => closed_ratio_tail c (k n) β (hk n) hβ.le
  refine (retains_mass ho h a hj hv hc).mono fun n hn => ?_
  exact from_center hv (Real.exp_pos _) (center_bound c (k n) β (hk n) hβ.le)
    (response_sum c (k n) β (hk n) hβ a).tsum_eq.symm hn

theorem pair_positive (hk : ∀ n, valid (Mode n P) (k n)) (hβ : 0 ≤ β)
    (u w : ℕ → Fin 4 → P) (x y : ∀ n, Site n)
    (ho : Vanishes (fun n => pairRatio c (k n) β (u n) (w n) (x n) (y n)))
    (hv : 0 < v)
    (hc : Covers (fun n => pairRatio c (k n) β (u n) (w n) (x n) (y n)) 0 v) :
    ∀ᶠ n in atTop, least (bare c β)*(v/2) <
      corr c (k n) β (u n) (w n) (x n) (y n) := by
  have h : Envelope (fun n => pairRatio c (k n) β (u n) (w n) (x n) (y n))
      (scalePrice (bare c β)) :=
    fun n => pair_ratio_tail c (k n) β (hk n) hβ _ _ _ _
  refine (retains_raw ho h hv hc).mono fun n hn => ?_
  exact from_center hv (Real.exp_pos _) (center_bound c (k n) β (hk n) hβ)
    (charge_sum c (k n) β (hk n) (u n) (w n) (x n) (y n)).tsum_eq.symm hn

theorem response_limit (hk : ∀ n, valid (Mode n P) (k n)) (hβ : 0 < β) (hK : 0 < K)
    (ho : Vanishes (empty (β:=β) c k))
    (he : ∀ m, Tendsto (fun n => closedRatio c (k n) β n (twice m)) atTop (𝓝 (shape K m)))
    (a : Bool) :
    Tendsto (fun n => β * stiffness c n (k n) β a) atTop (𝓝 (variance K)) ∧
      0 < variance K := by
  have h : Envelope (empty (β:=β) c k) (scalePrice (bare c β)) :=
    fun n => closed_ratio_tail c (k n) β (hk n) hβ.le
  have hh := sum_limit ho h he
  have ht := square_limit ho h he a
  rw [(shape_sum hK).tsum_eq] at hh
  rw [(square_sum hK a).tsum_eq] at ht
  have h₀ := theta_pos hK
  have hd := ht.div hh (by positivity)
  rw [sq, mul_div_mul_right _ _ h₀.ne'] at hd
  exact ⟨hd.congr (fun n => (response_quotient c (k n) β (hk n) hβ a).symm),variance_pos hK⟩

end PairLimit
end Plaquette
