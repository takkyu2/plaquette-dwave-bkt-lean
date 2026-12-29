module

public import Plaquette.HaloWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Pass the positive square root through the ordered infinite-volume limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Halo
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Lumen
variable {U W : ℕ → SpinWave.Point} {φ ψ : ℕ → ℕ} {κ θ : ℕ → ℝ} {a s : ℝ}

variable {Y : ℕ → Cell O I B} {A : ℕ → ArrayOf Z}

theorem interior {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hc : Tendsto (fun k : ℕ × ℕ => f k.1 k.2) grid (𝓝 a))
    (hf : ∀ᶠ n in atTop, Tendsto (f n) atTop (𝓝 (g n))) :
    Tendsto g atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf,eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp hc (ε/2) (by positivity))] with n hn hb
  exact lt_of_le_of_lt (le_of_tendsto (hn.dist tendsto_const_nhds)
    (hb.mono fun _ hu => hu.le)) (by linarith)

theorem ray (hf : far U W) (hK : 1344000 ≤ K) (hβ : 0 < β) (ha : 0 < a)
    (hk : Tendsto κ atTop (𝓝 K))
    (hs : ∀ᶠ d in atTop, Lumen.Reads (fun _ => Y d) β (κ d) ∧
      (∃ p M, Coverage (fun _ => Y d) V β p M) ∧ Tracks (fun _ => Y d) V β (A d))
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Prepared (Y ∘ φ) V β K a)
    (hp : ∀ᶠ d in atTop, 0 ≤ A d i j (U d) (W d)) :
    Tendsto (fun d => scale (κ d) (U d) (W d) * A d i j (U d) (W d)) atTop (𝓝 a) := by
  have hpos : 0 < K := by linarith
  have hh := field_square hf hK hβ h i j
  have hu := conversion_limit (β:=β) (Y:=Y) hf hpos hk (by
    filter_upwards [hs,hk.eventually (lt_mem_nhds hpos)] with d hd hK'
    obtain ⟨hr,⟨p,M,hc⟩,_⟩ := hd
    exact hc.common hK' hβ hr)
  let b (d n : ℕ) := scale (κ d) (U d) (W d) *
    corr (Y d) none β (V i) (V j) (place n (U d)) (place n (W d))
  have hl : 0 < Alder.lattice K := Real.exp_pos _
  have hq := (hh.div (hu.pow 2) (pow_ne_zero 2 hl.ne'))
  rw [mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 hl.ne')] at hq
  have hsq : Tendsto (fun k : ℕ × ℕ => b k.1 k.2 ^ 2) grid (𝓝 (a^2)) := by
    refine hq.congr' ?_
    filter_upwards [hu.eventually (lt_mem_nhds hl)] with k ht
    simp only [Pi.div_apply,convert_raw (L:=κ k.1),mul_pow,b]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')
  apply interior (f:=fun d n => |b d n|)
  · simpa only [Real.sqrt_sq_eq_abs,abs_of_pos ha] using hsq.sqrt
  filter_upwards [hs,hf.apart,hp] with d hd he h'
  have ha' := ((hd.2.2 i j _ _ he).const_mul (scale (κ d) (U d) (W d))).abs
  rwa [abs_of_nonneg (mul_nonneg (show 0 ≤ scale (κ d) (U d) (W d)
    from (Real.exp_pos _).le) h')] at ha'

end Halo
end Plaquette
