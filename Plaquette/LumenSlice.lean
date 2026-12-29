module

public import Plaquette.LumenScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single comparison hypothesis for the two ensembles, before normalizing their winding sums. -/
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

def Slice (G : Cell O I B) (k : ℕ → Option ℕ) (Y : ℕ → Cell O I B)
    (V : Z → Fin 4 → O) (β p : ℝ) :=
  ∀ᶠ n in atTop, valid (Mode n O) (k n) ∧
    River.Paired p n (closedRatio G (k n) β n) (closedRatio (Y n) none β n) ∧
    ∀ x y : Site n, x ≠ y → ∀ i j,
      River.Paired p n (pairRatio G (k n) β (V i) (V j) x y)
        (pairRatio (Y n) none β (V i) (V j) x y)

theorem same (G : Cell O I B) (V : Z → Fin 4 → O) (β p : ℝ) :
    Slice G (fun _ => none) (fun _ => G) V β p := by
  have he (n : ℕ) (f : Winding → ℝ) : River.Paired p n f f := by
    intro w
    rw [sub_self,abs_zero]
    exact mul_nonneg (River.loss_pos ..).le (Horizon.shell_pos _).le
  exact Eventually.of_forall fun n =>
    ⟨(fun _ h => by cases h),he _ _,fun _ _ _ _ _ => he _ _⟩

theorem Slice.zero (h : Slice G k Y V β p)
    (hz : Tendsto (fun n => zeroW (Y n) none β n) atTop (𝓝 a)) :
    Tendsto (fun n => zeroW G (k n) β n) atTop (𝓝 a) := by
  refine measured ((loss_fades p).mul (fun _ => River.all_nn) tendsto_const_nhds) hz ?_
  filter_upwards [h] with n hn
  exact hn.2.1.sum (closed_sum _ _ _ hn.1) (closed_sum _ _ _ (fun _ h => by cases h))

theorem Slice.seam (h : Slice G k Y V β p) :
    ∃ e, Fades e ∧ ∀ᶠ n in atTop, |ratio G (k n) β n - ratio (Y n) none β n| ≤ e n :=
  ⟨_,(loss_fades p).mul (fun _ => (Horizon.shell_pos (twice once)).le) tendsto_const_nhds,
    h.mono fun _ hn => hn.2.1 _⟩

end Lumen
end Plaquette
