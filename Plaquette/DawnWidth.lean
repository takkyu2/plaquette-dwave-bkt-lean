module

public import Plaquette.DawnMass
public import Plaquette.AlderScore
public import Plaquette.SwellObs
public import Plaquette.WaveCov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Identification by stiffness survives extracting boxes for the four-probe comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

theorem small_factor {a b r : ℝ} (hr : 0 < r)
    (h : ∀ e, 0 < e → e ≤ r → |a| ≤ b*e) : a = 0 := by
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh := ht.const_mul b
  rw [mul_zero] at hh
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hh ?_) (abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (ge_mem_nhds hr)] with e he he'
  exact h e he he'

def Reads (G : Cell O I B) (β K : ℝ) :=
  Tendsto (fun n => stiffness G n none β false) atTop (𝓝 (variance K / β))

variable {δ : ℕ → ℝ} {L : ℝ}

theorem identify (hK : 0 < K) (hβ : 0 < β) (hr : Reads G β K)
    (hl : 0 < L) (hκ : Tendsto κ atTop (𝓝 L)) (hφ : Tendsto φ atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0)) (hd' : ∀ i, 0 ≤ δ i)
    (hb : ∀ i, Box G V β p M α t (δ (φ i)) (κ i) D (φ i)) :
    L = K := by
  have hu := (hr.comp hφ).const_mul β
  rw [mul_div_cancel₀ _ hβ.ne'] at hu
  have hv := response_limit hl hκ
  refine response_injective hl hK (Eq.symm (sub_eq_zero.mp ?_))
  refine small_factor (r:=1/2) (b:=4*variance L) (by norm_num) ?_
  intro e he he'
  rw [mul_right_comm]
  refine le_of_tendsto_of_tendsto (hu.sub hv).abs (hv.const_mul _) ?_
  filter_upwards [hφ.eventually (prepare p M (by norm_num : (0:ℝ) < 1) hd hd' he)] with i hi
  exact hi.stiff he he' (hb i).lower (hb i).closed (fun _ h => by cases h) hβ false

end Alder
end Plaquette
