module

public import Plaquette.LumenProbe
public import Plaquette.LumenGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Shape-corrected leading coefficient for the electronic pair correlation on the whole torus. -/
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

def Remote (X W : (n : ℕ) → Site n) := Tendsto (fun n => R (X n - W n)) atTop atTop

theorem axis_far (D : ℕ) :
    ∀ᶠ k : ℕ × ℕ in grid, D < R (place k.2 (axis k.1)) := by
  apply eventually_curry_iff.mpr
  filter_upwards [along_axis.eventually (eventually_gt_atTop D)] with d hd
  filter_upwards [radius_eq (axis d) 0] with n hn
  have hp : place n 0 = 0 := by simp [place]
  rw [hp,sub_zero] at hn
  exact hd.trans_eq hn.symm

theorem Coverage.square (hc : Coverage Y V β p M) (hK : 1344000 ≤ K) (hβ : 0 < β)
    (hr : Reads Y β K) (hs : Tracks Y V β A) (ha : ∀ i, Leads K (A i i) a)
    (hxy : Remote X W) (i j : Z) :
    Tendsto (fun n => raw (Y n) V none β K (X n) (W n) i j ^ 2)
      atTop (𝓝 ((lattice K*a)^2)) := by
  have hp : 0 < K := by linarith
  apply grid_square
  intro t ht ht'
  obtain ⟨D,u,κ,hf,h⟩ := hc.fit ht ht'
  have hk := h.width hf hp hβ hr
  have hv := h.vacuum hf hp hk
  have hu (i) := at_axis hp hk hv hs (ha i)
  rw [sq (lattice K*a)]
  refine ⟨fun n => value (Y n) V β (κ n) (X n) (W n) i j,_,_,
    h.factor_limit hf hK hk X W,(hu i).mul (hu j),?_⟩
  filter_upwards [axis_far D,along_second.eventually h,
    along_second.eventually (hxy.eventually (eventually_gt_atTop D))] with k hd hb he
  refine ⟨raw_eq hb.lower,?_⟩
  simpa only [std,one_pow,mul_one] using rectangle hb.test he hd i j

end Lumen
end Plaquette
