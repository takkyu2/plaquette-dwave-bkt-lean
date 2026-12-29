module

public import Plaquette.LaceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniform convergence of the total free-energy difference on the full real axis. -/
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


theorem wave_log (hk : valid (Mode n P) k) (β : ℝ) (i : Bool) (t : ℝ) :
    free G n k β i t - free G n k β i 0 = (-β⁻¹) * Real.log (test G k β n (wave i t)) := by
  rw [wave_value hk,Real.log_div (phaseZ_pos G n k β i hk t).ne' (Z_pos G hk β).ne',
    mul_sub,free,free,Complex.ofReal_zero,phaseZ_zero,Complex.ofReal_re]

theorem Controls.estimate (hh : Controls G k β n L s) (hK : 0 < K) (hL : 0 < L)
    (i : Bool) (t : ℝ) : |test G k β n (wave i t) - curve K t| ≤ s + distance K L := by
  have h := hh _ (wave_unit i t)
  rw [wave_mean hL] at h
  exact (abs_sub_le _ (curve L t) _).trans (add_le_add h (curve_dist hK hL t))

theorem Controls.to_free (hh : Controls G k β n L s) (hK : 0 < K) (hL : 0 < L)
    (hk : valid (Mode n P) k) (hβ : 0 < β) (ha : 0 < a)
    (ht : ∀ t, 2*a ≤ curve K t) (he : s + distance K L < a) (i : Bool) (t : ℝ) :
    dist (shift β K t) (free G n k β i t - free G n k β i 0) * (β*a) ≤ s + distance K L := by
  have hu := hh.estimate hK hL i t
  rw [wave_log hk,Real.dist_eq,abs_sub_comm,shift,← mul_sub,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hβ)]
  rw [mul_mul_mul_comm,inv_mul_cancel₀ hβ.ne',one_mul]
  apply le_trans _ hu
  exact log_lip ha (by linarith only [ht t,he,(abs_le.mp hu).1]) (by linarith only [ht t,ha])

theorem trace_limit {j : ℕ → Option ℕ} {v κ : ℕ → ℝ} {φ : ℕ → ℕ}
    (hK : 0 < K) (hβ : 0 < β)
    (hv : Tendsto v atTop (𝓝 0)) (hκ : Tendsto κ atTop (𝓝 K))
    (hh : ∀ᶠ i in atTop, valid (Mode (φ i) P) (j (φ i)) ∧
        Controls G (j (φ i)) β (φ i) (κ i) (5*v i))
    (b : Bool) :
    TendstoUniformly
      (fun i t => free G (φ i) (j (φ i)) β b t - free G (φ i) (j (φ i)) β b 0)
      (shift β K) atTop := by
  obtain ⟨d,hd,hl⟩ := curve_floor hK
  have he : Tendsto (fun n => 5*v n + distance K (κ n)) atTop (𝓝 0) := by
    simpa using (hv.const_mul 5).add (law_distance hK hκ)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have ha := half_pos hd
  have hp := mul_pos hβ ha
  filter_upwards [hh,hκ.eventually (lt_mem_nhds hK),he.eventually (gt_mem_nhds ha),
    he.eventually (gt_mem_nhds (mul_pos hδ hp))] with n hn hk h₁ h₂ t
  exact (mul_lt_mul_iff_of_pos_right hp).mp
    ((hn.2.to_free hK hk hn.1 hβ ha (fun t => by linarith only [hl t]) h₁ b t).trans_lt h₂)

end SpinWave
end Plaquette
