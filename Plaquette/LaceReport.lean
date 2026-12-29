module

public import Plaquette.LumenLocal
public import Plaquette.WaveBridge
public import Plaquette.SlopeReport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The observed stiffness on one axis determines the full limiting free energy on each axis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096


open SpinWave PairLimit
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c : ℝ}

theorem joint_law (hc : 1344000 ≤ c) (hβ : 0 < β)
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K,
      Fit (values G v k β) (fun n => stiffness G n (k n) β) β c t n K ∧
        valid (Mode n P) (k n) ∧ Controls G (k n) β n K (5*t)) :
    SpinWave.Law (values G v k β) (fun n => stiffness G n (k n) β) β c ∧ FluxLimit G k β := by
  refine ⟨law_of hc hβ ?_,?_⟩
  · intro t ht hu
    filter_upwards [h t ht hu] with n hn
    exact hn.imp fun _ hh => hh.1
  intro φ i K hφ hK hs
  obtain ⟨ε,κ,hε,hv⟩ := SpinWave.select h
  have hq := hφ.tendsto_atTop.eventually hv
  have hm : ∀ᶠ n in atTop, κ (φ n) ∈ Set.Icc c (4000*c) :=
    hq.mono fun _ hn => ⟨hn.1.1,hn.1.2.1⟩
  have hv' : Tendsto (fun j => variance (κ (φ j))) atTop (𝓝 (variance K)) := by
    have h₁ := (hs.const_mul β)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hβ.ne'] at h₁
    have h₂ : Tendsto (fun j => β * stiffness G (φ j) (k (φ j)) β i -
        variance (κ (φ j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have hz : Tendsto (fun n => 5 * |ε (φ n)| * (5000*c)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,abs_zero,mul_zero,zero_mul] using
          ((hε.comp hφ.tendsto_atTop).abs.const_mul 5).mul_const (5000*c)
      refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hz
      filter_upwards [hq] with n hn
      have hh := Horizon.variance_near (hc.trans hn.1.1)
      refine (hn.1.2.2.2 i).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 5))
        (by linarith [hn.1.2.1]) (by linarith [hh.1]) (by positivity))
    simpa only [sub_sub_cancel,sub_zero] using h₁.sub h₂
  have h₀ : 0 < c := by linarith
  have hk (L : ℝ) (hl : c ≤ L) (_ : L ≤ 4000*c) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (hu : Tendsto ((κ ∘ φ) ∘ ψ) atTop (𝓝 L)) : L = K :=
    response_injective (h₀.trans_le hl) hK
      (tendsto_nhds_unique (response_limit (h₀.trans_le hl) hu) (hv'.comp hψ.tendsto_atTop))
  obtain ⟨_,_,_,rfl,hκ⟩ := pin (f:=κ ∘ φ) (P:=fun L => L = K) hm hk
    (fun _ _ _ _ x y => x.trans y.symm)
  refine ⟨?_,?_,?_,shift_periodic β _,shift_zero _ hK,fun _ ht hu => shift_strict hK hβ ht hu⟩
  · exact trace_limit hK hβ (hε.comp hφ.tendsto_atTop) hκ (hq.mono fun _ hn => hn.2)
  · exact angular_limit hK hβ (hε.comp hφ.tendsto_atTop) hκ (hq.mono fun _ hn => hn.2)
  exact Slope.report hK hβ (hε.comp hφ.tendsto_atTop) hκ (hq.mono fun _ hn => hn.2) hs

theorem aligned_of (hc : 1344000 ≤ c) (hβ : 0 < β)
    (hl : ∃ z, Tendsto (fun n => stiffness G n (k n) β false) atTop (𝓝 z))
    (hlocal : Resolved G v k β)
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K,
      Fit (values G v k β) (fun n => stiffness G n (k n) β) β c t n K ∧
        valid (Mode n P) (k n) ∧ Controls G (k n) β n K (5*t)) :
    Aligned G v k β c := by
  obtain ⟨⟨κ,hf,_,_,hidentify⟩,hflux⟩ := joint_law hc hβ h
  obtain ⟨z,hz⟩ := hl
  obtain ⟨K,hk,_,_⟩ := hidentify id false z strictMono_id hz
  have hp : 0 < K := by linarith [hk.1]
  have ht : Tendsto κ atTop (𝓝 K) := hk.2.2.2.2.1
  have hx : PairScale.Scaling G v k β κ K := by
    apply PairScale.scaling hβ hp ht
    filter_upwards [hf.1,h (1/100000) (by norm_num) le_rfl] with n hn hh
    obtain ⟨_,_,hv,_⟩ := hh
    exact ⟨hv,le_trans (by linarith only [hc]) hn.1,fun x y hxy i j => hn.2.2 x y hxy (some (i,j))⟩
  obtain ⟨W,hW,ha⟩ := hlocal
  have hd := hW.decay strictMono_id (hf.1.mono fun _ hn => hn.2.2) hp ht
  refine ⟨K,κ,hf,hk,?_,⟨W,hW,ha K hp hd
    (hf.1.mono fun _ hn => ⟨_,hn.2.2⟩)⟩,?_,hflux id false K strictMono_id hp (hk.2.2.2.2.2 false),hx⟩
  · intro x y a hd
    simpa only [sub_add_cancel,zero_add] using (hf.2.2 x y a hd).add (eta_limit hp ht)
  intro φ W hφ hW
  exact hW.decay hφ (hf.1.mono fun _ hn => hn.2.2) hp (ht.comp hφ.tendsto_atTop)

theorem normal_of
    (hi : ∀ᶠ n in atTop, ∀ x y : Site n,
      (∀ i j, |corr G (k n) β (v i) (v j) x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
      |avgCorr G v (k n) β x y| ≤ 96*(1/2:ℝ)^R (y-x))
    (hs : ∀ i, Tendsto (fun n => stiffness G n (k n) β i) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, Wake.Flat G n (k n) β) : NormalPlane G v k β :=
  ⟨hi,hs,hf,PairScale.limited (hi.mono fun _ hn x y => (hn x y).1)⟩

end Result
end Plaquette
