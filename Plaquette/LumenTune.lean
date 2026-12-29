module

public import Plaquette.LumenOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform marked and unmarked estimates with a log-weighted error. -/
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

open Coarse Coarse.Choices Plaquette.Test
variable {d m l N : ℕ} {a b ε : ℝ}

theorem tune (hd : 4003 ≤ lengthR d) (ht : 0 < t) :
    ∃ N l, ∀ᶠ n in atTop, ∀ a, Stretch a (lengthR d) →
      Seed.Reed.Tune n a (tail hd n) t N l := by
  obtain ⟨ε,N,l,he,ho⟩ := uniform_order d ht
  have h₀ := (error_zero d 1 1).comp (deep hd)
  refine ⟨N,l,?_⟩
  filter_upwards [Horizon.band hd, fits hd zero_le_one zero_le_one,h₀.eventually (ge_mem_nhds he)]
    with n hn h he' a ha
  refine ⟨_,?_,fun F hf hb hs =>
    Seed.Reed.exact_mark hf hb hs ha (ho a ha.big) (less_cal ha.big h.1) he'⟩
  intro w hw
  refine hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)
  rw [size_twice]
  unfold Harmonic.size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

theorem ready (p M : ℝ) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ α : ℝ, 1/256 < α → α ≤ 1/4 → Alder.Prepared p M α t n := by
  filter_upwards [Alder.prepared p M (α:=1/256) (by norm_num) ht,
    (total_zero p M 1).eventually (ge_mem_nhds (show 0 < 1/256*t by positivity))] with n hn hh α ha hu
  exact ⟨hn.free,(total_mono (by linarith : 0 ≤ 2*α) (by linarith) p M n).trans
    (hh.trans (mul_le_mul_of_nonneg_right ha.le ht.le)),hn.close⟩

end Lumen
end Plaquette
