module

public import Plaquette.Position
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Exact separation of strong squares and weak links in the subdivided four-site array. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

abbrev Extra (r m q : ℕ) :=
  (Bead r × ZMod (m+1) × ZMod (m+1) × Fin 4) ⊕ (Bool × Fin r × Channel m q)

variable {n r m q : ℕ} (x : Site n) (z : Face r m)

def extra (g lam : ℝ) (a : Extra r m q) : Link (Orb r m) :=
  inside 0 g lam (.inr a)

def links (r m q : ℕ) (g lam : ℝ) (x : Site n) : Op (Modes n r m) :=
  ∑ a : Extra r m q, both (move x x (extra g lam a))

theorem extra_t (g lam : ℝ) (a : Extra r m q) :
    |(extra g lam a).2.2| ≤ |weak m g| + |lam * weak m g| := by
  rcases a with (⟨z,i,j,v⟩|⟨b,i,c,s,k,u⟩)
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

def innerBudget (r m q : ℕ) (g lam : ℝ) : ℝ :=
  Fintype.card (Extra r m q) * (4 * (|weak m g| + |lam * weak m g|))

theorem links_bound (r m q : ℕ) (g lam : ℝ) (x : Site n) :
    Bound (links r m q g lam x) (innerBudget r m q g lam) := by
  refine Bound.sum_const (f := fun a : Extra r m q => both (move x x (extra g lam a))) ?_
  intro a
  have h := move_bound x x (extra g lam a)
  exact (h.add h.transpose).mono (by linarith [extra_t g lam a])

theorem distant_links {x y : Site n} (hy : y ≠ x) (g lam : ℝ)
    (A : Op Local.Orb) : Commute (links r m q g lam y) (Wedge.embed (place x z) A) :=
  Commute.sum_left _ _ _ fun a _ => distant_both hy hy z (extra g lam a) A

theorem lift_site (U μ : ℝ) :
    Wedge.embed (place x z) (U • Local.doubles.mat - μ • Local.electrons.mat) =
      ∑ j, siteTerm U (-μ) x (z.1,z.2,j) := by
  rw [map_sub]
  simp only [Local.doubles_eq,Local.electrons_eq,map_smul,map_sum,map_add,map_mul,
    Wedge.number_eq,place_eq,siteTerm,neg_smul,smul_sum,smul_add,sum_add_distrib,sum_neg_distrib,
    sub_eq_add_neg,neg_add]

theorem lift_move (i j : Fin 4) (t : ℝ) :
    Wedge.embed (place x z) ((-t) • (Local.transfer2 i j).mat) =
      move x x ((z.1,z.2,i),(z.1,z.2,j),t) := by
  simp only [Local.tr2_eq,map_smul,map_sum,Wedge.hop_eq,place_eq,move]

theorem lift_edge (i j : Fin 4) (t : ℝ) :
    Wedge.embed (place x z) ((-t) • both (Local.transfer2 i j).mat) =
      both (move x x ((z.1,z.2,i),(z.1,z.2,j),t)) := by
  rw [← lift_move,both,both,smul_add,map_add,← Wedge.trans,transpose_smul]

theorem lift_edges (d : ℝ) :
    Wedge.embed (place x z) (Local.unitEdges.mat + d • Local.diagEdges.mat) =
      ∑ j, both (move x x (face d z.1 z.2 j)) := by
  have he (i : Fin 4) :
      Wedge.embed (place x z) (-(both (Local.transfer2 i (i+1)).mat)) =
        both (move x x (face d z.1 z.2 (.inl i))) := by
    simpa only [neg_one_smul,face] using lift_edge x z i (i+1) 1
  have hd :
      Wedge.embed (place x z) (d • Local.diagEdges.mat) =
        ∑ i : Fin 2, both (move x x (face d z.1 z.2 (.inr i))) := by
    rw [Local.diag_eq,smul_neg,← neg_smul,smul_add,map_add,
      lift_edge,lift_edge,Fin.sum_univ_two]
    rfl
  rw [map_add,hd,Fintype.sum_sum_type,Local.unit_eq,← sum_neg_distrib,map_sum]
  exact congrArg (· + _) (sum_congr rfl fun i _ => he i)

theorem lift_local (U d μ : ℝ) :
    Wedge.embed (place x z) (Local.localH U d μ) =
      (∑ j, siteTerm U (-μ) x (z.1,z.2,j)) +
      ∑ j, both (move x x (face d z.1 z.2 j)) := by
  rw [← lift_site,← lift_edges,← map_add]
  congr 1
  unfold Local.localH Local.bare
  abel

def atoms (r m : ℕ) (U d μ : ℝ) (x : Site n) : Op (Modes n r m) :=
  ∑ z : Face r m, Wedge.embed (place x z) (Local.localH U d μ)

theorem onsite_eq (r m q : ℕ) (U d g lam μ : ℝ) :
    onsite (model r m q U d g lam μ) x = atoms r m U d μ x + links r m q g lam x := by
  have ha (a : Extra r m q) : inside d g lam (.inr a) = extra g lam a := by
    rcases a with (⟨z,i,j,v⟩|⟨b,i,c,s,k,u⟩) <;> rfl
  simp only [onsite,model,atoms,links,Inside,Orb,Face,Extra,lift_local,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ha,sum_add_distrib,add_assoc]
  rfl

end Square
end Plaquette
