module

public import Plaquette.RingMacroscopic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! All grand-canonical field values in the Legendre window admit a full spin-wave limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096


open Track Square Cellar Cellar.Wire
variable {c r m q : ℕ} {P : Tuning} {B : Provision c r m q} {σ : ℝ}

theorem window_aligned (h : Window P B σ) :
    Aligned (hub P r m q) (corner r) (fun _ => none) P.β c := by
  have hC : 1344000 ≤ (c:ℝ) := by linarith [h.great]
  obtain ⟨_,hmin,hmax,_,_,ha'⟩ := h.measured
  apply aligned_of hC h.e h.stiffness_limit h.resolved
  intro τ hτ hτ'
  filter_upwards [ha' τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,hs,hf,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,readout hC hk hk' (lt_of_lt_of_le (by norm_num) hmin.le) hmax
    (fun i => thin hp hτ (hs.1 i)) ?_,(fun _ h => by cases h),
    fun f h => (hf f h).trans (by linarith)⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => normalized_of (h₃ i j).1,normalized_of h₄.1⟩

end Result
end Plaquette
