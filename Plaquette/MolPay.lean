module

public import Plaquette.MolReserveDebit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compare the energy paid by the actual Gibbs state with the state missing half a cell. -/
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

variable {C : Board (Labels n r m) n} {b₀ : ℝ}

theorem energy_comparison {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H E : Sq κ} (h : H.IsSymm) (e : E.IsSymm) :
    β * Gibbs.avg ((-β) • H) E ≤ β * Gibbs.avg ((-β) • (H-E)) E := by
  let A := (-β) • H
  let D := (-β) • (H-E)
  have ha : A.IsSymm := h.smul _
  have hd : D.IsSymm := (h.sub e).smul _
  have he : D-A = β • E := by unfold D A;module
  have hh : A-D = -(β • E) := by rw [← he,neg_sub]
  have ht := Gibbs.endpoint ha hd (le_refl _)
  have hs := Gibbs.endpoint hd ha (le_refl _)
  have hl := ht.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,hh,he,map_neg,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hl
  have hc := (le_mul_iff_one_le_left (exp_trace_pos ha)).mp hl
  linarith only [Real.one_le_exp_iff.mp hc]

theorem Physical.real_cost [Nonempty (Labels n r m)]
    (h : Physical C l U d b₀) (hl : Matches l U d) (hβ : 0 ≤ β)
    (s : Finset (Bond n)) (v : Site n) :
    β * Gibbs.avg ((-β) • C.base s) (paycell r m l U d v) ≤
      Fintype.card (Face r m) * debit β b₀ := by
  have ht := h.reserve_cost hl hβ s {v}
  have he := reserve_sym l U d r m {v}
  have hm := energy_comparison (β:=β) (C.base_symm s) he
  simpa [reserve] using hm.trans ht

end Seam
end Mol
end Plaquette
