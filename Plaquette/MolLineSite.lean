module

public import Plaquette.MolLineRead
public import Plaquette.MolLead
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unit charge carried by an oriented electronic hop. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

def dotV (v w : V) : ℝ := if v=w then 1 else 0
def dropV (G : RouteMap V E) (v : V) (e : E) := dotV v (G.dst e) - dotV v (G.src e)

omit [DecidableEq J] in
theorem number_real (B : Tag J → Rep κ) : (localN B).IsSymm := by
  simp only [IsSymm,localN,N,transpose_sum,← Rep.tr,number_sym.eq]

omit [DecidableEq V] [DecidableEq J] in
theorem numbers_away {A : Finset V} {Y : Sq κ}
    (hy : Away M A (tint _ Y)) (hv : v ∉ A) : Commute (localN (M v)) Y :=
  Commute.sum_left _ _ _ fun i _ => tint_comm (hy v hv i numberOp)

omit [DecidableEq J] in
theorem count_site (h : Family M) (v u : V) (i : Tag J) (x : Channel) (b : Bool) :
    lie (localN (M v)) ((M u i).atSite (Mol.field (M u i) x b)) =
      (dotV v u * polarity b) • (M u i).atSite (Mol.field (M u i) x b) := by
  by_cases he : v=u
  · subst u
    rw [localN_one (h.back v),dotV,ite_eq_left rfl,one_mul]
    simp only [Mol.field,arm_eq,lie_sub,count_act,map_sub,map_smul,smul_sub]
  rw [dotV,ite_eq_right he,zero_mul,zero_smul]
  exact lie_eq_zero (Commute.sum_left _ _ _ fun j _ => (h.cross he j i).left num_even _)

omit [DecidableEq J] [DecidableEq E] in
theorem count_forward (h : Family M) (G : RouteMap V E) (v : V) (e : E) (i j : Tag J) :
    lie (localN (M v)) (forward (M (G.src e) i) (M (G.dst e) j)) =
      dropV G v e • forward (M (G.src e) i) (M (G.dst e) j) := by
  simp only [forward,lie_last,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [shaft,lie_smul,lie_mul,count_site h,count_site h,Matrix.smul_mul,Matrix.mul_smul,← add_smul,smul_comm (1/2:ℝ)]
  simp [polarity,dropV,sub_eq_add_neg,add_comm]

omit [DecidableEq E] [DecidableEq O] [DecidableEq J] in
theorem count_current (P : Tuning) (G : RouteMap V E) (S : Shifts J O)
    (L : Seating V J ρ) (v : V) (e : E) :
    lie (localN (plate L v)) (currentOp P G S L e) =
      dropV G v e • currentOp P G S L e := by
  rw [currentOp,lie_smul,smul_comm (dropV G v e)]
  simp only [lie_last,count_forward (seated L),smul_sum]
end Cellar.Wire
end Mol
end Plaquette
