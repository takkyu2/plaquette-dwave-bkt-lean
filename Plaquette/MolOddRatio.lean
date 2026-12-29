module

public import Plaquette.MolJoinSeam
public import Plaquette.MolPairDefect
public import Plaquette.OddRatio
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Odd harmonics are exponentially suppressed relative to the zero winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Flux Harmonic
variable {P : Cellar.Wire.Tuning} {c₀ : ℝ}

def prefactor (p : ℝ) := 4 * Real.exp (32*Real.pi*p) / least p

theorem center_mix {x c f p y : ℝ} (h : 2*|x| ≤ 4*f*(2*Real.exp (32*Real.pi*p)*y))
    (hf : 0 ≤ f) (hy : 0 < y) (hc : least p ≤ c) :
    |x/y/c| ≤ prefactor p * f := by
  have ht : 0 < least p := Real.exp_pos _
  have hs : |x/y| ≤ 4*Real.exp (32*Real.pi*p)*f := by
    rw [abs_div,abs_of_pos hy,div_le_iff₀ hy]
    linarith
  rw [abs_div,abs_of_pos (ht.trans_le hc),prefactor,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hs (ht.trans_le hc).le).trans
    (div_le_div_of_nonneg_left (by positivity) ht hc)

theorem odd_ratio (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b τ)
    (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (n : ℕ) (a : Bool) (j : Winding) (hj : ¬Even (j a))
    (B : Sq (RealIndex n r m)) (hB : Test B) (p : AnglesR)
    (hp : placed (hub P r m c₀) none β B p) :
    let c := hub P r m c₀
    |joint c none β B j / emptyW c none β n 0| ≤ prefactor (Harmonic.bare c β) * τ^side n := by
  intro c
  have hk : valid (Mode n (Molecule.Orb r m)) none := by intro j e; contradiction
  have hs := halve (projected c none β hk B) a
    (fun x => (run_net c n β B hp a x).le.trans
      ((run_gap n B hB h₀ hg' hβ hb ht ht' a _).trans
        (mul_le_mul_of_nonneg_left (real_cover c n none β hk hβ _) (by positivity)))) j hj
  rw [Complex.norm_real,Real.norm_eq_abs] at hs
  exact center_mix hs (by positivity) (Z_pos c hk β) (center_bound c none β hk hβ)

theorem both_odd (h₀ : Cheap P r m c₀)
    (hg' : P.g ≤ threshold r m (size r m) b τ)
    (hβ : 0 ≤ β) (hb : β*P.g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (n : ℕ) (a : Bool) (j : Winding) (hj : ¬Even (j a)) :
    let c := hub P r m c₀
    |closedRatio c none β n j| ≤ prefactor (Harmonic.bare c β) * τ^side n ∧
      ∀ (u w : Fin 4 → Molecule.Orb r m) (x y : Site n),
        |pairRatio c none β u w x y j| ≤ prefactor (Harmonic.bare c β) * τ^side n := by
  intro c
  have hk : valid (Mode n (Molecule.Orb r m)) none := by intro j e; contradiction
  exact ⟨odd_ratio h₀ hg' hβ hb ht ht' n a j hj 1 test_id 0
    (placed_one c none β hk),fun u w x y =>
      odd_ratio h₀ hg' hβ hb ht ht' n a j hj _ (test_pair u w x y) _
        (placed_pair c none β hk u w x y)⟩

end Seam
end Mol
end Plaquette
