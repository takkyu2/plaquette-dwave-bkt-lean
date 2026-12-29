module

public import Plaquette.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Only half of the isolated positive Hamiltonian is needed to control the cost of a local reset. The other half will pay for complex sign variables. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

def debit (β b : ℝ) := 512 + 16 * β * b^2 / Local.gap

theorem debit_pos {β : ℝ} (hb : 0 ≤ β) (b : ℝ) : 0 ≤ debit β b := by
  unfold debit Local.gap; positivity

variable [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H D W R : Sq κ} {r β : ℝ}

theorem absolute_cost {α : Type} [Fintype α] {A : α → Sq κ} (hα : Fintype.card α = 256)
    (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (hr : 0 ≤ r)
    (hg : ∀ x : κ → ℝ, (Local.gap/2) * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x)) :
    β * Gibbs.avg ((-β) • H) D ≤ debit β r := by
  let ω := Gibbs.avg ((-β) • H)
  have hs := hh.smul (-β)
  have hm : Local.gap/2 * ω R ≤ ω D := by
    rw [← smul_eq_mul (Local.gap/2),← map_smul]
    exact Gibbs.mono hs fun x => by simpa [smul_mulVec,dotProduct_smul] using hg x
  have ht := Gibbs.drop_sum hh hβ hR hA ha hc hd hw 0
  dsimp only at ht
  rw [hα,neg_zero,Real.exp_zero,zero_mul,sub_zero,mul_one,Nat.cast_ofNat] at ht
  have hf := (abs_le.mp (Gibbs.proj_cross hs hR hw hr)).1
  obtain ⟨hp,hq,_⟩ := Gibbs.root_bound hs hR
  have hu := Gibbs.absorb (show 0 < Local.gap/2 by norm_num [Local.gap]) r hp
  have he : ω D / 2 - 8 * r^2 / Local.gap ≤ ω D + ω (R * W) - r * ω R := by
    have hl := mul_le_mul_of_nonneg_left hq hr
    unfold Local.gap at *
    linarith
  have hi := (mul_le_mul_of_nonneg_left he hβ).trans ht
  unfold debit
  change β * ω D ≤ _
  unfold Local.gap at *
  linarith only [hi]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : Local.Orb ↪ ι)
    (f : Amplify (Fock ι) κ) {l : Local.Levels} {U d : ℝ}
open Local

def retain (l : Levels) (U d : ℝ) := (1/2:ℝ) • ambient v f (base l U d)

omit [Nonempty κ] in
theorem retain_gap (h : Matches l U d) (x : κ → ℝ) :
    (gap/2) * (x ⬝ᵥ (ambient v f (high l) *ᵥ x)) ≤ x ⬝ᵥ (retain v f l U d *ᵥ x) := by
  rw [retain,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have he : gap * (x ⬝ᵥ (ambient v f (high l) *ᵥ x)) ≤ x ⬝ᵥ (ambient v f (base l U d) *ᵥ x) :=
    f.compare (Wedge.compare v (high_gap h)) x
  linarith

theorem retain_cost (h : Matches l U d)
    (hh : H.IsSymm) (hβ : 0 ≤ β) (hw : Bound W r) (hr : 0 ≤ r)
    (hc : ∀ A, Commute (H - retain v f l U d - W) (ambient v f A)) :
    β * Gibbs.avg ((-β) • H) (retain v f l U d) ≤ debit β r := by
  have ha : ∑ i, (ambient v f (drop l i))ᵀ * ambient v f (drop l i) =
      ambient v f (high l) := by
    simp only [← ambient_adj,← map_mul,← map_sum,drop_all]
  exact absolute_cost (by simp [Fock,Orb]) hh hβ (ambient_high v f l) ha
    (fun i => by rw [retain,Matrix.smul_mul,← map_mul,h.drop_zero,map_zero,smul_zero])
    (fun i => hc _) (by rw [retain,Matrix.mul_smul,← map_mul,h.high_base]) hw hr
    (retain_gap v f h)

end Odd
end Plaquette
