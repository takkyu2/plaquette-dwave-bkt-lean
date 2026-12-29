module

public import Plaquette.MolIntraTaylor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A one-sided lower bound on the full electronic partition function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Intra
open Duo
variable {e f : Edge J}

theorem rot_tr (X Y : Sq κ) (g : ℝ) : (exp (rot X g Y)).trace = (exp Y).trace := by
  have he : exp ((-g) • X) * exp (g • X) = 1 := by
    rw [neg_smul,← Matrix.exp_add_of_commute _ _ ((Commute.refl (g • X)).neg_left),
      neg_add_cancel,exp_zero]
  have hh : exp ((-g) • X) = (exp (g • X))⁻¹ := by rw [neg_smul,Matrix.exp_neg]
  rw [rot,hh,Matrix.exp_conj _ _ (Matrix.isUnit_exp _),← hh,trace_mul_comm,
    ← Matrix.mul_assoc,he,one_mul]

theorem rot_symmetric (h : Xᵀ = -X) (hy : Y.IsSymm) (g : ℝ) : (rot X g Y).IsSymm := by
  rw [IsSymm,rot,(rot_orth h g).1,transpose_mul,transpose_mul,transpose_transpose,hy.eq,
    Matrix.mul_assoc]

theorem through (E : Corner ι κ) (hx : E.P * X * E.P = Y) (Z : Sq κ) :
    ‖Y - E.P * Z * E.P‖ ≤ ‖Z - X‖ := by
  rw [← hx,norm_sub_rev,← sub_mul,← mul_sub]
  simpa only [one_mul,mul_one] using product_le
    (product_le (short E.proj) (le_refl ‖Z-X‖)) (short E.proj)

def weight (M : Tag J → Rep κ) (l : Levels) (U d γ g β : ℝ) :=
  (exp (Intra.exact M l U d γ g β)).trace

variable [Nonempty J] [Nonempty κ]

omit [Nonempty J] [DecidableEq J] in
theorem weight_pos (hb : Back M) (l : Levels) (U d γ g β : ℝ) :
    0 < weight M l U d γ g β := exp_trace_pos ((real_sym hb l U d γ g).smul _)

theorem lower (hb : Back M) (hs : Size J κ) (hl : Matches l U d) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hβ : 0 ≤ β) (hu : β*g^2 ≤ 2) (he : 2*toll3 J*g ≤ 1) :
    (exp (Twins.oven J ((β*g^2)*(rates l).J) (rates l) γ)).trace ≤
      3 * weight M l U d γ g β := by
  have hr := rot_symmetric (S_skew M l U d) ((real_sym hb l U d γ g).smul (-β)) g
  have hc := through (board hb l).full (compressed hb hl γ g β)
    (rot (S M l U d) g (Intra.exact M l U d γ g β))
  have hu' : β*(toll3 J*g^3) ≤ 1 := by
    have hh := toll3_nn J
    linarith only [he,mul_le_mul_of_nonneg_right hu (show 0 ≤ toll3 J*g by positivity)]
  have hp := (board hb l).full.compare (panel_size hb hs l) (Twins.oven_sym ..) hr
    (δ:=1) (hc.trans (by
      rw [Intra.exact,rot_scale,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left (cubic hb hl hγ hg) hβ).trans hu'))
  rw [rot_tr] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9])
    (weight_pos hb l U d γ g β).le)

end Intra

end Cellar
end Mol
end Plaquette
