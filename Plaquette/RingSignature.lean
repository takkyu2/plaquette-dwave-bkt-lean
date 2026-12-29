module

public import Plaquette.StemLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the grand and canonical widths from the same limiting sequence of local probes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

open SpinWave PairLimit

theorem read_signature {c β : ℝ} {S : ℕ → ℕ → ℝ} {F₀ u : ℕ → ℝ} {W : Set ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hw : IsClosed W)
    (hs : ∀ D, Tendsto (fun n => S n D) atTop (𝓝 (u D)))
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K,
      Measured S F₀ β c t n K ∧ K ∈ W) :
    ∃ K, 0 < K ∧ K ∈ W ∧ Signature u K ∧ Tendsto F₀ atTop (𝓝 (variance K/β)) := by
  obtain ⟨ε,κ,hε,hh⟩ := SpinWave.select h
  obtain ⟨K,hk,_,ht⟩ := identify (S:=S) hc (fun D => ⟨u D,hs D⟩) (κ:=κ)
    (hh.mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.1.2.2.1⟩)
  have hp := hc.trans_le hk
  refine ⟨K,hp,hw.mem_of_tendsto ht (hh.mono fun _ hn => hn.2),?_,?_⟩
  · intro D hd
    refine Power.limit hp ht ((hs D).div_const 64) ?_
    filter_upwards [hh,eventually_ge_atTop (2*(D+1))] with n hn hD
    exact hn.1.2.2.1 D hd (by unfold side;omega)
  have hv := response_limit hp ht
  have he : Tendsto (fun n => β*F₀ n - variance (κ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hz : Tendsto (fun n => 5*ε n*variance (κ n)) atTop (𝓝 0) := by
      simpa using (hε.const_mul 5).mul hv
    exact squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
      (hh.mono fun _ hn => hn.1.2.2.2) hz
  simpa only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ hβ.ne'] using
    (he.add hv).div_const β

end Stem
end Plaquette
