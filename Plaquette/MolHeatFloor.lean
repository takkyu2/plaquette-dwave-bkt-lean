module

public import Plaquette.MolSeamPhysical
public import Plaquette.Polydisc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Retain Boltzmann suppression of excited molecular states in the high-temperature comparison. -/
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


def debt (β x : ℝ) := 8*β*x^2 / Mol.gap + 32768*Real.exp (-(β*Mol.gap/4))

theorem debt_nn (hb : 0 ≤ β) (x : ℝ) : 0 ≤ debt β x := by
  unfold debt Mol.gap
  positivity

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H D W Q : Sq κ} {u : ℝ}

theorem thermal_cost {α : Type} [Fintype α] {A : α → Sq κ} (hα : Fintype.card α = 16384)
    (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hR : Projection Q) (hA : ∑ i, (A i)ᵀ * A i = Q)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : Q * D = D) (hw : Bound W u) (hu : 0 ≤ u)
    (hg : ∀ x : κ → ℝ, Mol.gap * (x ⬝ᵥ (Q *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x)) :
    β * Gibbs.avg ((-β) • H) D ≤ debt β u := by
  let ω := Gibbs.avg ((-β) • H)
  have hs := hh.smul (-β)
  have hm : Mol.gap * ω Q ≤ ω D := by
    rw [← smul_eq_mul Mol.gap,← map_smul]
    exact Gibbs.mono hs fun x => by simpa [smul_mulVec,dotProduct_smul] using hg x
  have ht := Gibbs.drop_sum hh hβ hR hA ha hc hd hw (β*Mol.gap/4)
  dsimp only at ht
  rw [hα,Nat.cast_ofNat] at ht
  have hf := (abs_le.mp (Gibbs.proj_cross hs hR hw hu)).1
  obtain ⟨hp,hq,_⟩ := Gibbs.root_bound hs hR
  have hv := Gibbs.absorb (show 0 < Mol.gap by norm_num [Mol.gap]) u hp
  have he : ω D / 2 - 4 * u^2 / Mol.gap ≤
      ω D + ω (Q * W) - u * ω Q - Mol.gap/4 * ω Q := by
    linarith [mul_le_mul_of_nonneg_left hq hu]
  have hi := mul_le_mul_of_nonneg_left he hβ
  unfold debt
  change β * ω D ≤ _
  simp only [div_eq_mul_inv _ Mol.gap] at hi ⊢
  linarith only [ht,hi]

theorem bare_cost (v : Rep κ) (h : Matches l U d)
    (hh : H.IsSymm) (hβ : 0 ≤ β) (hw : Bound W u) (hu : 0 ≤ u)
    (hc : ∀ A, Commute (H - v.atSite (Mol.base l U d) - W) (v.atSite A)) :
    β * Gibbs.avg ((-β) • H) (v.atSite (Mol.base l U d)) ≤ debt β u := by
  have ha : ∑ i, (v.atSite (Mol.drop l i))ᵀ * v.atSite (Mol.drop l i) =
      v.atSite (high l) := by
    simp only [← v.tr,← map_mul,← map_sum,drop_all]
  exact thermal_cost (by simp [Fock,Orb]) hh hβ (v.proj (high_proj l)) ha
    (fun i => by rw [← map_mul,h.drop_zero,map_zero]) (fun i => hc _)
    (by rw [← map_mul,h.high_base]) hw hu (representation_gap h v)

end Seam
end Mol
end Plaquette
