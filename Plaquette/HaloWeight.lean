module

public import Plaquette.HaloTrack
public import Plaquette.HaloGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Separate the drifting square lattice factor from the exact two-point observable. -/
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

def conversion (G : Cell O I B) (β K L : ℝ) (u v : Point) (n : ℕ) :=
  renorm (Lumen.ratio G none β n) (place n u) (place n v) / scale L u v *
    (zeroW G none β n / Horizon.mass K (place n u) (place n v))

theorem convert_raw (G : Cell O I B) (V : Z → Fin 4 → O) (β K L : ℝ)
    (u v : Point) (i j : Z) (n : ℕ) :
    localRaw G V β K u v i j n = conversion G β K L u v n *
      (scale L u v * corr G none β (V i) (V j) (place n u) (place n v)) := by
  have hp : scale L u v ≠ 0 := (Real.exp_pos _).ne'
  unfold localRaw raw Lumen.read conversion zeroW
  simp only [div_eq_mul_inv]
  field_simp

theorem conversion_limit (hf : far U W) (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K))
    (h : ∀ᶠ d in atTop, Tendsto (fun n => zeroW (Y d) none β n) atTop (𝓝 (theta (κ d)^2)) ∧
      Tendsto (fun n => Lumen.ratio (Y d) none β n) atTop (𝓝 (bead (κ d)))) :
    Tendsto (fun k : ℕ × ℕ => conversion (Y k.1) β K (κ k.1) (U k.1) (W k.1) k.2)
      grid (𝓝 (Alder.lattice K)) := by
  have ht : Tendsto (fun i => theta (κ i) ^ 2) atTop (𝓝 (theta K ^ 2)) := by
    refine (mass_limit hK hk (φ:=id) tendsto_id 0 0).congr' ?_
    filter_upwards [hk.eventually (lt_mem_nhds hK)] with i hi
    exact mass_self hi _
  have hz := iterated (f:=fun d n => zeroW (Y d) none β n) (h.mono fun _ hx => hx.1) ht
  have hm : Tendsto (fun k : ℕ × ℕ => Horizon.mass K (place k.2 (U k.1)) (place k.2 (W k.1)))
      grid (𝓝 (theta K ^ 2)) :=
    along_grid (f:=fun d n => Horizon.mass K (place n (U d)) (place n (W d)))
      (Eventually.of_forall fun d =>
        mass_limit hK (κ:=fun _ => K) tendsto_const_nhds (φ:=id) tendsto_id _ _)
  have hg := gain_limit (q:=fun d n => Lumen.ratio (Y d) none β n) hf hK hk (h.mono fun _ hx => hx.2)
  have hp := pow_ne_zero 2 (theta_pos hK).ne'
  simpa only [conversion,div_self hp,mul_one,Pi.div_apply] using hg.mul (hz.div hm hp)

end Halo
end Plaquette
