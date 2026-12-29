module

public import Plaquette.TwigPush
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Resolving the two molecular parities and then the orbital channels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

theorem decode_pair (S : Solid n) (V : Bool → Op I)
    (h : ∀ q, Both R (∑ t, fare S.ζ q t • V t)) (u : Bool) : Both R (V u) := by
  have hz : 0 < 1 - (1-S.ζ)^2 := by
    nlinarith only [S.off.1,mul_le_mul_of_nonneg_left S.zeta_one S.off.1.le]
  have hh := (h u).sub ((h (!u)).scale (1-S.ζ))
  apply Both.unscale hz.ne'
  convert hh using 1
  cases u <;> simp [fare] <;> module

theorem decode (S : Solid n) (v w : Station I)
    (hv : ∀ p q i j, v p i = v q j → p = q)
    (hw : ∀ p q i j, w p i ≠ v q j)
    (h : ∀ q i, Reach R (v q i) (bus v w S.ξ S.ζ)) (t : Bool) (j : Orb) :
    Held R (w t j) := by
  refine recover (orbit_pos S) (fun k => create order (w t k)) ?_ j
  intro i
  refine decode_pair S (fun u => ∑ k, orbit S.ξ i k • create order (w u k)) ?_ t
  intro q
  rw [← push_bus v w hv hw S.ξ S.ζ q i]
  exact h q i

theorem positive_rate (S : Solid n) (k : Port) (u : Bool) : 0 < channelRate S k u := by
  apply mul_pos (weight_pos S k)
  cases u
  · exact div_pos (by linarith only [S.zeta_one]) (by norm_num)
  exact div_pos S.off.1 (by norm_num)

theorem signal_single (v : Orb ↪ I) (k : Orb) (q : Bool) :
    signal v (.inr k) q = modeOp q (v k) := by
  simp [signal,prong,factor]

theorem source_modes (v : Station I) (h : ∀ s k q, merge v s k q ∈ R)
    (t : Bool) (i : Orb) : Held R (v t i) := by
  have hm (q : Bool) : modeOp q (v t i) ∈ R := by
    have hf := h false (.inr i) q
    have ht := h true (.inr i) q
    simp [merge,signal_single,Local.polarity] at hf ht
    have hu : (2 : ℝ) • modeOp q (v t i) ∈ R := by
      cases t
      · convert R.add_mem hf ht using 1
        module
      · convert R.sub_mem hf ht using 1
        module
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using R.smul_mem hu (2:ℝ)⁻¹
  exact ⟨hm false,hm true⟩

end Fold
end Dimer
end Mol
end Plaquette
