module

public import Plaquette.FerryReach
public import Plaquette.MolRainMarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A larger but volume-independent local constant. The denominator is unchanged. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Track.Rain
open Harmonic Plaquette.Mol.Cellar.Wire

set_option synthInstance.maxSize 4096

def wide (a K : ℝ) := max K (K * Ferry.feeAt a Ferry.length)

theorem wide_le (a K : ℝ) : K ≤ wide a K := le_max_left _ _

theorem enlarge {n r m : ℕ} {c : ℝ} {P : Tuning} {σ s K M a L : ℝ} {X : InsertOp n r m} {w : Winding}
    (h : 1 ≤ K) (hm : M ≤ wide a K * 2)
    (hp : Air.Pair L (factor K n r) M
      (record P c σ s (1:InsertOp n r m) 0) (record P c σ s X w)) :
    AnalyticPair P c σ s (wide a K) L X w := by
  obtain ⟨F,G,hf,hg,hp⟩ := hp
  have hk : 0 ≤ K := by linarith
  have he : factor K n r ≤ factor (wide a K) n r := by
    have ht : 0 ≤ totalK K n r := by rw [extent];positivity
    have hu : totalK K n r ≤ totalK (wide a K) n r := by
      rw [extent,extent]
      exact pow_le_pow_left₀ (pow_nonneg hk _) (pow_le_pow_left₀ hk (wide_le a K) _) _
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self ht hu) (Real.exp_pos _).le
  refine ⟨F,G,hf,hg,fun z hz => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hp z hz
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

theorem AnalyticPair.expand {n r m : ℕ} {c : ℝ} {P : Tuning} {σ s K L : ℝ} {X : InsertOp n r m} {w : Winding}
    (hp : AnalyticPair P c σ s K L X w) (a : ℝ) (h : 1 ≤ K) :
    AnalyticPair P c σ s (wide a K) L X w :=
  enlarge (P:=P) (c:=c) (σ:=σ) (s:=s) (X:=X) (w:=w) h (mul_le_mul_of_nonneg_right (wide_le a K) (by norm_num)) hp

end Mol.Track.Rain
end Plaquette
