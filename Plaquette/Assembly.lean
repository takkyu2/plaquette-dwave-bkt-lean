module

public import Plaquette.Cut
public import Plaquette.Surface
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact electronic Hamiltonian with arbitrary admissible changes
of the bonds between coarse cells. Uniform constants can depend on the
fixed motif, never on n. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
open Tensor Net
set_option synthInstance.maxSize 4096

def outerBudget (m q : ℕ) (g lam : ℝ) := 262144 * halfBudget m q g lam

def contact (r m q : ℕ) (g lam h : ℝ) :=
  8 * |h| + innerBudget r m q g lam + 4 * outerBudget m q g lam

theorem half_nonneg (m q : ℕ) (g lam : ℝ) : 0 ≤ halfBudget m q g lam := by
  unfold halfBudget
  positivity

theorem outer_nonneg (m q : ℕ) (g lam : ℝ) : 0 ≤ outerBudget m q g lam := by
  unfold outerBudget halfBudget
  positivity

theorem contact_nonneg (r m q : ℕ) (g lam h : ℝ) : 0 ≤ contact r m q g lam h := by
  unfold contact innerBudget outerBudget halfBudget
  positivity

theorem contact_le (r m q : ℕ) (g lam h : ℝ) :
    outerBudget m q g lam ≤ contact r m q g lam h := by
  have hp : 0 ≤ innerBudget r m q g lam := by unfold innerBudget; positivity
  unfold contact
  linarith [abs_nonneg h,outer_nonneg m q g lam]

variable {n r m q : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (f : Amplify (Space n r m) τ)

def center (q : ℕ) (U d g lam μ : ℝ) :=
  f.op (∑ x : Site n, onsite (model r m q U d g lam μ) x)

def physical (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) :=
  f.op (both (transfer (model r m q U d g lam μ) e))

theorem physical_eq (q : ℕ) (U d g lam μ : ℝ) :
    f.op (H (model r m q U d g lam μ) n) =
      center f q U d g lam μ + ∑ e, physical f q U d g lam μ e := by
  simp only [H,center,physical,map_add,map_sum]

theorem physical_across (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) :
    Across f e (physical f q U d g lam μ e) (2 * halfBudget m q g lam) := by
  have ht := transfer_across f e q U d g lam μ
  rw [physical,both,map_add,f.adj,two_mul]
  exact ht.add ht.tr

theorem cut_links (q : ℕ) (g lam : ℝ) (x : Site n) (z : Face r m) (A : Op Local.Orb) :
    Commute ((∑ y : Site n, links r m q g lam y) - links r m q g lam x)
      (Wedge.embed (place x z) A) := by
  rw [← add_sum_erase _ _ (mem_univ x),add_sub_cancel_left]
  exact Commute.sum_left _ _ _ fun y hy => distant_links z (mem_erase.mp hy).1 g lam A

variable {f} {U d g lam μ : ℝ} {l : Local.Levels} {V : Bond n → Sq τ}

theorem boundary_cut (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (x : Site n) (z : Face r m) (A : Op Local.Orb) :
    Commute ((∑ e, V e) - ∑ e ∈ starAt x, V e) (Local.ambient (place x z) f A) := by
  rw [← sum_sdiff_eq_sub (subset_univ _)]
  refine Commute.sum_left _ _ _ fun e he => ?_
  have hn := mt star_iff.mpr (mem_sdiff.mp he).2
  exact (hv e).away x (fun h => hn (.inl h)) (fun h => hn (.inr h)) z A

theorem boundary_bound (hv : ∀ e, Across f e (V e) (outerBudget m q g lam)) (x : Site n) :
    Bound (∑ e ∈ starAt x, V e) (4 * outerBudget m q g lam) := by
  refine (Bound.sum (d := starAt x) (b := fun _ => outerBudget m q g lam)
    (fun e _ => (hv e).bound)).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast stars_card x) (outer_nonneg _ _ _ _)

def exposed (f : Amplify (Space n r m) τ) (q : ℕ)
    (g lam μ : ℝ) (l : Local.Levels) (V : Bond n → Sq τ) (x : Site n) (z : Face r m) :=
  f.op (chemical x z l μ) + f.op (links r m q g lam x) + ∑ e ∈ starAt x, V e

theorem exposed_bound (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (x : Site n) (z : Face r m) :
    Bound (exposed f q g lam μ l V x z) (contact r m q g lam (Local.mu l.X l.Y - μ)) :=
  ((f.bound (chemical_bound x z l μ)).add (f.bound (links_bound _ _ _ _ _ _))).add
    (boundary_bound hv x)

theorem exposed_away (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (x : Site n) (z : Face r m) (A : Op Local.Orb) :
    Commute (center f q U d g lam μ + ∑ e, V e -
      Local.ambient (place x z) f (Local.base l U d) -
      exposed f q g lam μ l V x z) (Local.ambient (place x z) f A) := by
  have he := (((cut_atoms x z l U d μ A).add_left
      (cut_links q g lam x z A)).map f.op).add_left (boundary_cut hv x z A)
  simp only [map_add,map_sub] at he
  simp only [center,onsite_eq,sum_add_distrib,map_add,Local.ambient,AlgHom.comp_apply,exposed]
  convert he using 1
  abel

end Square
end Plaquette
