module

public import Plaquette.MolSeamPhysical
public import Plaquette.StablePair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Every corner pair preserves coarse cell parity. -/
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

structure Test (B : Sq (RealIndex n r m)) : Prop where
  bound : Bound B 1
  keep : ∀ i j : RealIndex n r m, B i j ≠ 0 →
    ∀ x, oddBit (totalCount x i.val) = oddBit (totalCount x j.val)

theorem test_id : Test (1:Sq (RealIndex n r m)) := by
  refine ⟨Bound.one,fun i j h x => ?_⟩
  have he : i = j := by by_contra hh; simp [hh] at h
  rw [he]

theorem test_pair (u w : Fin 4 → Molecule.Orb r m) (x y : Site n) :
    Test (block none (observable u w x y)) := by
  refine ⟨(observable_bound u w x y).restrict (e := (Subtype.val : RealIndex n r m → _))
    Subtype.val_injective,fun i j h v => ?_⟩
  let f : Site n → ℝ := fun z => if z = v then 1 else 0
  have he := ((pair_shift f u x).mul (pair_shift f w y).transpose).block none i j h
  dsimp only [f] at he
  rw [← count_real,← count_real] at he
  have hh : (totalCount v i.val:ℝ) - totalCount v j.val = 2 ∨
      (totalCount v i.val:ℝ) - totalCount v j.val = -2 ∨
      (totalCount v i.val:ℝ) = totalCount v j.val := by
    split_ifs at he <;> first | left; linarith | right; left; linarith | right; right; linarith
  have hn : totalCount v i.val = totalCount v j.val+2 ∨
      totalCount v j.val = totalCount v i.val+2 ∨ totalCount v i.val = totalCount v j.val := by
    rcases hh with ht|ht|ht
    · exact .inl (by exact_mod_cast (show (totalCount v i.val:ℝ) = totalCount v j.val+2 by linarith))
    · exact .inr (.inl (by exact_mod_cast (show (totalCount v j.val:ℝ) = totalCount v i.val+2 by linarith)))
    exact .inr (.inr (by exact_mod_cast ht))
  apply Bool.eq_iff_iff.mpr
  simp [oddBit]
  omega

theorem Test.quiet {B : Sq (RealIndex n r m)} (h : Test B) (z : ℂ) (hz : |z.re| + |z.im| = 1) :
    Quiet (pbit (n:=n) (r:=r) (m:=m)) (dbl (z • liftR B)) := by
  have hh := h.bound.dbl z
  rw [hz,one_mul] at hh
  refine ⟨hh,fun i j he => funext fun x => h.keep i.1 j.1 ?_ x⟩
  intro h₀
  apply he
  simp [dbl,h₀]

end Seam
end Mol
end Plaquette
