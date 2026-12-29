module

public import Plaquette.LumenWidth
public import Plaquette.LumenDrift
public import Plaquette.DawnLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The zero-winding normalization converges along the same sequence of varying cells. -/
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

def zeroW (G : Cell O I B) (k : Option ℕ) (β : ℝ) (n : ℕ) := 1/emptyW G k β n 0

theorem Fits.vacuum (h : Fits Y V β p M t u κ D) (hf : Fades u)
    (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) :
    Tendsto (fun i => zeroW (Y i) none β i) atTop (𝓝 (theta K ^ 2)) := by
  have ht : Tendsto (fun i => theta (κ i) ^ 2) atTop (𝓝 (theta K ^ 2)) := by
    refine (mass_limit hK hk (φ:=id) tendsto_id 0 0).congr' ?_
    filter_upwards [h] with i hi
    exact mass_self (by linarith only [hi.lower]) _
  have hl : Tendsto (leak p) atTop (𝓝 0) := by simpa using goes_away p 0
  have hh : Tendsto (fun n => deviation (5*u n) (leak p n)) atTop (𝓝 0) := by
    simpa [deviation] using ((hf.zero.const_mul 5).mul (hl.const_add 1)).add hl
  have hu := (hh.mul ht).add (total_zero p M 1)
  rw [zero_mul,add_zero] at hu
  have he : Tendsto (fun i => zeroW (Y i) none β i - theta (κ i) ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
    filter_upwards [h] with i hi
    exact hi.closed.plain (by linarith only [hi.lower])
      (closed_sum _ none β (fun _ h => by cases h))
  simpa only [sub_add_cancel,zero_add] using he.add ht

theorem Coverage.common (hc : Coverage Y V β p M)
    (hK : 0 < K) (hβ : 0 < β) (hr : Reads Y β K) :
    Tendsto (fun i => zeroW (Y i) none β i) atTop (𝓝 (theta K ^ 2)) ∧
    Tendsto (fun n => ratio (Y n) none β n) atTop (𝓝 (bead K)) := by
  obtain ⟨D,u,κ,hf,h⟩ := hc.fit (t:=1/100) (by norm_num) le_rfl
  have hk := h.width hf hK hβ hr
  exact ⟨h.vacuum hf hK hk,(normalization hf hK hk h).1⟩

end Lumen
end Plaquette
