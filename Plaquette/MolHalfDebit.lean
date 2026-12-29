module

public import Plaquette.MolReset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Removing half of the local energy costs a bounded amount in scaled pressure. -/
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

variable {κ : Type}
def debit (β b : ℝ) := 32768 + 16 * β * b^2 / Mol.gap

theorem debit_pos {β : ℝ} (hb : 0 ≤ β) (b : ℝ) : 0 ≤ debit β b := by
  unfold debit Mol.gap; positivity

variable [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H D W R : Sq κ} {r β : ℝ}

theorem absolute_cost {α : Type} [Fintype α] {A : α → Sq κ} (hα : Fintype.card α = 16384)
    (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (hr : 0 ≤ r)
    (hg : ∀ x : κ → ℝ, (Mol.gap/2) * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x)) :
    β * Gibbs.avg ((-β) • H) D ≤ debit β r := by
  let ω := Gibbs.avg ((-β) • H)
  have hs := hh.smul (-β)
  have hm : Mol.gap/2 * ω R ≤ ω D := by
    rw [← smul_eq_mul (Mol.gap/2),← map_smul]
    exact Gibbs.mono hs fun x => by simpa [smul_mulVec,dotProduct_smul] using hg x
  have ht := Gibbs.drop_sum hh hβ hR hA ha hc hd hw 0
  dsimp only at ht
  rw [hα,neg_zero,Real.exp_zero,zero_mul,sub_zero,mul_one,Nat.cast_ofNat] at ht
  have hf := (abs_le.mp (Gibbs.proj_cross hs hR hw hr)).1
  obtain ⟨hp,hq,_⟩ := Gibbs.root_bound hs hR
  have hu := Gibbs.absorb (show 0 < Mol.gap/2 by norm_num [Mol.gap]) r hp
  have he : ω D / 2 - 8 * r^2 / Mol.gap ≤ ω D + ω (R * W) - r * ω R := by
    have hl := mul_le_mul_of_nonneg_left hq hr
    rw [show Mol.gap = (29:ℝ)/2500 by norm_num [Mol.gap]] at *
    linarith
  have hi := (mul_le_mul_of_nonneg_left he hβ).trans ht
  unfold debit
  change β * ω D ≤ _
  rw [show Mol.gap = (29:ℝ)/2500 by norm_num [Mol.gap]] at *
  linarith only [hi]

variable (v : Rep κ) {l : Levels} {U d : ℝ}

def retain (l : Levels) (U d : ℝ) := (1/2:ℝ) • v.atSite (base l U d)

omit [Nonempty κ] in
theorem retain_gap (h : Matches l U d) (x : κ → ℝ) :
    (gap/2) * (x ⬝ᵥ (v.atSite (high l) *ᵥ x)) ≤ x ⬝ᵥ (retain v l U d *ᵥ x) := by
  rw [retain,smul_mulVec,dotProduct_smul,smul_eq_mul]
  linarith only [representation_gap h v x]

theorem retain_cost (h : Matches l U d)
    (hh : H.IsSymm) (hβ : 0 ≤ β) (hw : Bound W r) (hr : 0 ≤ r)
    (hc : ∀ A, Commute (H - retain v l U d - W) (v.atSite A)) :
    β * Gibbs.avg ((-β) • H) (retain v l U d) ≤ debit β r := by
  have ha : ∑ i, (v.atSite (Mol.drop l i))ᵀ * v.atSite (Mol.drop l i) =
      v.atSite (high l) := by
    simp only [← v.tr,← map_mul,← map_sum,drop_all]
  exact absolute_cost (by simp [Fock,Orb]) hh hβ (v.proj (high_proj l)) ha
    (fun i => by rw [retain,Matrix.smul_mul,← map_mul,h.drop_zero,map_zero,smul_zero])
    (fun i => hc _) (by rw [retain,Matrix.mul_smul,← map_mul,h.high_base]) hw hr
    (retain_gap v h)

end Seam
end Mol
end Plaquette
