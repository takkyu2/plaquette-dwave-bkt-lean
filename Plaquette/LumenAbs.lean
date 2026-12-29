module

public import Plaquette.LumenCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The squared comparison fixes the magnitude, including after projection onto a charge sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

variable {A : ArrayOf Z} {k : ℕ → Option ℕ}

theorem magnitude {f g b : ℕ → ℝ} (ha : 0 ≤ a)
    (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 (a^2))) (hb : Tendsto b atTop (𝓝 1))
    (he : Tendsto (fun n => g n-b n*f n) atTop (𝓝 0)) :
    Tendsto (fun n => |g n|) atTop (𝓝 a) := by
  have ht : Tendsto (fun n => |f n|) atTop (𝓝 a) := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg ha] using h.sqrt
  have hu : Tendsto (fun n => |b n * f n|) atTop (𝓝 a) := by
    simpa only [abs_mul,abs_one,one_mul] using hb.abs.mul ht
  have hv : Tendsto (fun n => |g n| - |b n*f n|) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_abs_sub_abs_le ..)
      (by simpa only [abs_zero] using he.abs)
  simpa only [zero_add,sub_add_cancel] using hv.add hu

theorem Slice.magnitude (h : Slice G k Y V β p) (hK : 134400000 < K) (ha : 0 ≤ a)
    (hq : Tendsto (fun n => ratio (Y n) none β n) atTop (𝓝 (bead K)))
    (hxy : Remote X W)
    (hv : Tendsto (fun n => raw (Y n) V none β K (X n) (W n) i j ^ 2) atTop (𝓝 (a^2))) :
    Tendsto (fun n => |raw G V (k n) β K (X n) (W n) i j|) atTop (𝓝 a) := by
  obtain ⟨e,hf,he⟩ := h.seam
  exact Lumen.magnitude ha hv (relative hf (Real.exp_pos _) hq he X W)
    (h.compare hK (measured hf hq he) hxy i j)

end Lumen
end Plaquette
