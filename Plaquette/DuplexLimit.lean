module

public import Plaquette.DuplexTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Joint thermodynamic convergence on the entire real twist plane. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}


open Wake (price)
theorem joint_dist (hK : 0 < K) (hL : 0 < L) (t u : ℝ) :
    |curve L t * curve L u - curve K t * curve K u| ≤ 2 * distance K L := by
  have hh := (wave_unit false u).bdd hL
  rw [wave_mean hL] at hh
  have ht := (wave_unit false t).bdd hK
  rw [wave_mean hK] at ht
  rw [show curve L t * curve L u - curve K t * curve K u =
    (curve L t - curve K t)*curve L u + curve K t*(curve L u - curve K u) by ring,two_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hh).trans (curve_dist hK hL t))
    ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (curve_dist hK hL u))

theorem Controls.joint (hh : Controls G k β n L s) (hK : 0 < K) (hL : 0 < L)
    (t u : ℝ) :
    |test G k β n (jointWave t u) - curve K t * curve K u| ≤ s + 2 * distance K L := by
  have h := hh _ (joint_unit t u)
  rw [joint_mean hL] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (joint_dist hK hL t u))

theorem Controls.to_price (hh : Controls G k β n L s) (hK : 0 < K) (hL : 0 < L)
    (hk : valid (Mode n P) k) (hβ : 0 < β) (ha : 0 < a)
    (ht : ∀ t u, 2*a ≤ curve K t * curve K u)
    (he : s + 2*distance K L < a) (t u : ℝ) :
    dist (shift β K t + shift β K u)
      (price G n k β t u - price G n k β 0 0) * (β*a) ≤ s + 2*distance K L := by
  have hu := hh.joint hK hL t u
  rw [joint_log hk,Real.dist_eq,abs_sub_comm,shift,shift,← mul_add,
    ← Real.log_mul (curve_pos hK t).ne' (curve_pos hK u).ne',← mul_sub,abs_mul,abs_neg,
    abs_of_pos (inv_pos.mpr hβ)]
  rw [mul_mul_mul_comm,inv_mul_cancel₀ hβ.ne',one_mul]
  apply le_trans _ hu
  exact log_lip ha (by linarith only [ht t u,he,(abs_le.mp hu).1]) (by linarith only [ht t u,ha])

theorem angular_limit {j : ℕ → Option ℕ} {v κ : ℕ → ℝ} {φ : ℕ → ℕ}
    (hK : 0 < K) (hβ : 0 < β)
    (hv : Tendsto v atTop (𝓝 0)) (hκ : Tendsto κ atTop (𝓝 K))
    (hh : ∀ᶠ i in atTop, valid (Mode (φ i) P) (j (φ i)) ∧
        Controls G (j (φ i)) β (φ i) (κ i) (5*v i)) :
    TendstoUniformly
      (fun i (p : ℝ × ℝ) => price G (φ i) (j (φ i)) β p.1 p.2 - price G (φ i) (j (φ i)) β 0 0)
      (fun p : ℝ × ℝ => shift β K p.1 + shift β K p.2) atTop := by
  obtain ⟨d,hd,hl⟩ := curve_floor hK
  have he : Tendsto (fun n => 5*v n + 2*distance K (κ n)) atTop (𝓝 0) := by
    simpa using (hv.const_mul 5).add ((law_distance hK hκ).const_mul 2)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have ha := half_pos (mul_pos hd hd)
  have hp := mul_pos hβ ha
  filter_upwards [hh,hκ.eventually (lt_mem_nhds hK),he.eventually (gt_mem_nhds ha),
    he.eventually (gt_mem_nhds (mul_pos hδ hp))] with n hn hk h₁ h₂ p
  have hb (t u) : 2*(d*d/2) ≤ curve K t * curve K u := by
    rw [show 2*(d*d/2) = d*d by ring]
    exact mul_le_mul (hl t) (hl u) hd.le (curve_pos hK _).le
  exact (mul_lt_mul_iff_of_pos_right hp).mp
    ((hn.2.to_price hK hk hn.1 hβ ha hb h₁ p.1 p.2).trans_lt h₂)

end SpinWave
end Plaquette
