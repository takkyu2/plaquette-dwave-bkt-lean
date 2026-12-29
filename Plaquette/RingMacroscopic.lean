module

public import Plaquette.RingCommon
public import Plaquette.CanonicalReport
public import Plaquette.GrandReport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Macroscopic power and flux parameters are determined by either helicity modulus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096


open SpinWave PairLimit
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c K : ℝ}

theorem at_response (hc : 0 < c) (hβ : 0 < β) (hK : 0 < K) (h : Aligned G v k β c)
    (ht : Tendsto (fun n => stiffness G n (k n) β false) atTop (𝓝 (variance K / β))) :
    Macroscopic G v k β c K := by
  obtain ⟨J,hj⟩ := h
  have hI := hj.choose_spec.2.1
  have hj' : 0 < J := hc.trans_le hI.1
  have hx : Tendsto (fun n => stiffness G n (k n) β false) atTop (𝓝 (variance J / β)) :=
    hI.2.2.2.2.2 false
  have he := response_injective hj' hK ((div_left_inj₀ hβ.ne').mp (tendsto_nhds_unique hx ht))
  exact he ▸ hj


end Result
end Plaquette
