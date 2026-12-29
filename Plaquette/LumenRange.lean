module

public import Plaquette.LumenTune
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A finite family of dyadic depths suffices on the whole interval of fields. -/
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

structure Fades (u : ℕ → ℝ) : Prop where
  zero : Tendsto u atTop (𝓝 0)
  log : Tendsto (fun n => ell n * u n) atTop (𝓝 0)
  nn : ∀ n, 0 ≤ u n

def Stage (t a E : ℝ) (D n : ℕ) :=
  ∃ N l e, Coarse.Firth.floor N l ≤ D ∧ 0 ≤ e ∧ e ≤ E ∧
    Seed.Reed.Tune n a e t N l ∧
    ∀ w, Horizon.near n (twice w) → Coarse.Background.shortBand n (l+1) w

theorem stage (d : ℕ) (ht : 0 < t) :
    ∃ D u, Fades u ∧ ∀ᶠ n in atTop, ∀ a, Stretch a (lengthR d) → Stage t a (u n) D n := by
  by_cases hd : 4003 ≤ lengthR d
  · obtain ⟨N,l,h⟩ := tune hd ht
    refine ⟨Firth.floor N l,tail hd,⟨(error_zero d 1 1).comp (deep hd),log_tail hd,tail_nn hd⟩,?_⟩
    filter_upwards [h,Alder.narrow_event l] with n hn hl a ha
    exact ⟨_,_,_,le_rfl,tail_nn hd n,le_rfl,hn a ha,hl⟩
  exact ⟨0,fun _ => 0,⟨tendsto_const_nhds,by simp,fun _ => le_rfl⟩,
    Eventually.of_forall fun _ _ ha => (hd ha.large).elim⟩

theorem stages (b : ℝ) (ht : 0 < t) :
    ∃ D u, Fades u ∧ ∀ᶠ n in atTop, ∀ a, Big a → a ≤ b → Stage t a (u n) D n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b^101)
  choose D u hf hh using fun d => stage d ht
  let v (n : ℕ) := ∑ d ∈ range N, u d n
  have hv : Fades v := by
    refine ⟨?_,?_,fun n => sum_nonneg fun d _ => (hf d).nn n⟩
    · simpa only [v,sum_const_zero] using
        (tendsto_finsetSum (range N) fun d _ => (hf d).zero)
    simpa only [v,sum_const_zero,Finset.mul_sum] using
      (tendsto_finsetSum (range N) fun d _ => (hf d).log)
  refine ⟨(range N).sup D,v,hv,?_⟩
  filter_upwards [(eventually_all_finset (range N)).mpr (fun d _ => hh d)] with n hn a ha hb
  obtain ⟨d,hd⟩ := ha.dyadic
  have hm : d ∈ range N := mem_range.mpr (by exact_mod_cast (depth_bound hd hb).trans hN)
  obtain ⟨N₀,l,e,h₁,h₂,h₃,h₄,h₅⟩ := hn d hm a hd
  exact ⟨N₀,l,e,h₁.trans (le_sup hm),h₂,h₃.trans (single_le_sum (f:=fun i => u i n)
    (fun i _ => (hf i).nn n) hm),h₄,h₅⟩

end Lumen
end Plaquette
