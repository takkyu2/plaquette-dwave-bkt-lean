module

public import Plaquette.MolIntraSecond
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A quantitative single-vertex Taylor bound. All constants are independent of the ambient lattice. -/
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

theorem tax_sym (J : Type) [Fintype J] (L R : Rep κ) (l : Levels) (U d γ : ℝ) : (tax J L R l U d γ).IsSymm := by
  have hh : volts.IsSymm := number_sym.sub ((show (1:Op Orb).IsSymm from transpose_one).smul _)
  exact (((L.sym hh).add (R.sym hh)).smul _).add ((show (1:Sq κ).IsSymm from transpose_one).smul _)

omit [DecidableEq J] in
theorem S_skew (M : Tag J → Rep κ) (l : Levels) (U d : ℝ) : (S M l U d)ᵀ = -S M l U d := by
  simp only [S,blade,transpose_smul,transpose_sum,rotor_skew,sum_neg_distrib,smul_neg]

omit [DecidableEq J] in
theorem real_sym (hb : Back M) (l : Levels) (U d γ g : ℝ) : (trueH M l U d γ g).IsSymm := by
  have ht : (T M).IsSymm := by
    rw [T,IsSymm,transpose_smul,transpose_sum]
    exact congrArg _ (sum_congr rfl fun e _ => (beam_sym (split hb e)).eq)
  have hv : (V M l U d γ).IsSymm := by
    rw [V,IsSymm,transpose_smul,transpose_sum]
    exact congrArg _ (sum_congr rfl fun e _ => (tax_sym J _ _ _ _ _ _).eq)
  exact ((core_sym ..).add (ht.smul _)).add (hv.smul _)

def scale (J : Type) [Fintype J] := Fintype.card (Edge J) * (800:ℝ)
def toll3 (J : Type) [Fintype J] :=
  2*scale J*(2*scale J*(2*scale J*(Fintype.card (Tag J) * blockPrice))) +
  2*scale J*(2*scale J*(Fintype.card (Edge J) * (16:ℝ))) +
  2*scale J*(Fintype.card (Edge J) * taxPrice)

theorem toll3_nn (J : Type) [Fintype J] : 0 ≤ toll3 J := by
  have hh := blockPrice_pos
  unfold toll3 scale taxPrice
  positivity

theorem bracket_cost (hs : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) : ‖lie X Y‖ ≤ 2*a*b :=
  (lie_norm ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hy
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hs)))

variable [Nonempty J] [Nonempty κ]

omit [DecidableEq J] in
theorem cubic (hb : Back M) (hl : Matches l U d) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) :
    ‖rot (S M l U d) g (trueH M l U d γ g) -
      approx2 (S M l U d) (core M l U d) (T M) (V M l U d γ) g‖ ≤ toll3 J*g^3 := by
  have hu := unit_cost J
  have hs : ‖S M l U d‖ ≤ scale J := by
    simpa only [one_mul] using!
      by_scale hu (sum_norm fun e => rotor_cost (split hb e) hl)
  have ht : ‖T M‖ ≤ Fintype.card (Edge J)*16 := by
    simpa only [one_mul] using! by_scale hu (sum_norm fun e =>
      short_beam (M (left e)) (M (right e)))
  have hp : |(population J)⁻¹| ≤ 1 := by
    rw [← unit_sq,abs_mul];simpa only [one_mul] using! mul_le_mul hu hu (abs_nonneg _) zero_le_one
  have hv : ‖V M l U d γ‖ ≤ Fintype.card (Edge J)*taxPrice := by
    simpa only [one_mul] using! by_scale hp (sum_norm fun e =>
      tax_cost J hl hγ (M (left e)) (M (right e)))
  exact expansion hg
    (fun _ _ => (rot_bound (S_skew ..) _ _).trans (bracket_cost hs (bracket_cost hs
      (bracket_cost hs (core_cost M hl)))))
    (fun _ _ => (rot_bound (S_skew ..) _ _).trans (bracket_cost hs (bracket_cost hs ht)))
    (fun _ _ => (rot_bound (S_skew ..) _ _).trans (bracket_cost hs hv))

end Intra

end Cellar
end Mol
end Plaquette
