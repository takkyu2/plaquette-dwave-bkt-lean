module

public import Plaquette.PeakSlope
public import Plaquette.PeakThermal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The top d-wave eigenvalue in the critical and normal regions and absence of macroscopic order at all positive temperatures. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  (G : Cell P I E) (v : Copy m → Fin 4 → P) (j : ℕ → Option ℕ) (β : ℝ)

def Scaling (κ : ℕ → ℝ) (K : ℝ) :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    (∀ᶠ n in atTop, (side n:ℝ)^(2-SpinWave.eta (κ n))/1024 ≤ r n ∧
          r n ≤ 8*(side n:ℝ)^(2-SpinWave.eta (κ n))) ∧
    Tendsto r atTop atTop ∧ Tendsto (fun n => r n/(side n:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (r n) / Real.log (side n)) atTop (𝓝 (2-SpinWave.eta K))

def Limited :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    ∀ᶠ n in atTop, |r n| ≤ 3072

def Subextensive :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    Tendsto (fun n => r n/(side n:ℝ)^2) atTop (𝓝 0)

variable {G v j β} {κ : ℕ → ℝ} {K : ℝ}

theorem exponent_le (hK : 1 ≤ K) : SpinWave.eta K ≤ 1 := by
  unfold SpinWave.eta
  rw [div_le_iff₀ (by have := Real.pi_pos;positivity),one_mul]
  nlinarith [Real.pi_gt_three]

theorem scaling (hb : 0 < β) (hk : 0 < K) (ht : Tendsto κ atTop (𝓝 K))
    (h : ∀ᶠ n in atTop, valid (Mode n P) (j n) ∧ 1 ≤ κ n ∧ ∀ x y : Site n,
      x ≠ y → ∀ i l, SpinWave.Power (κ n) (R (x-y)) (corr G (j n) β (v i) (v l) x y)) :
    Scaling G v j β κ K := by
  obtain ⟨r,hr⟩ := peaks G v j β
  have ha : ∀ᶠ n in atTop, Bracket n (SpinWave.eta (κ n)) (r n) := by
    filter_upwards [h,eventually_ge_atTop 2048] with n hn hN
    exact thermal_cold (hr n) hn.1 hb hN hn.2.1 hn.2.2
  have hs := SpinWave.eta_limit hk ht
  refine ⟨r,hr,ha,growth (h.mono fun _ hn => exponent_le hn.2.1) ha,
    subextensive (SpinWave.eta_pos hk) hs ?_,slope hs ha⟩
  filter_upwards [ha] with n hn
  rw [abs_of_pos (lt_of_lt_of_le (by have := length_pos n;positivity) hn.1)]
  exact hn.2

theorem limited (h : ∀ᶠ n in atTop, ∀ x y : Site n, ∀ i l,
    |corr G (j n) β (v i) (v l) x y| ≤ 96*(1/2:ℝ)^R (y-x)) : Limited G v j β := by
  obtain ⟨r,hr⟩ := peaks G v j β
  refine ⟨r,hr,?_⟩
  have hm : Nonempty (Copy m) := ⟨false,0⟩
  filter_upwards [h] with n hn
  exact normal_bound (hr n) (correlation_symm ..) (fun x i y l => hn x y i l)

theorem finite_temperature (G : Cell P I E) (v : Copy m → Fin 4 → P) (j : ℕ → Option ℕ)
    (hv : ∀ᶠ n in atTop, valid (Mode n P) (j n)) (hb : 0 < β) :
    Subextensive G v j β := by
  obtain ⟨r,hr⟩ := peaks G v j β
  have hm : Nonempty (Copy m) := ⟨false,0⟩
  have hu : eta G β ≤ 1 := by
    unfold eta
    have hh := budget_nonneg G
    rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith
  refine ⟨r,hr,subextensive (eta_pos G hb.le) (tendsto_const_nhds (x:=eta G β)) ?_⟩
  filter_upwards [hv] with n hn
  exact critical_bound (hr n) (correlation_symm ..) hu
    (fun x i y l => power_bound G hn hb.le (v i) (v l) x y)

end PairScale
end Plaquette
