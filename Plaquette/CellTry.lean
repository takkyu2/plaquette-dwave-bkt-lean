module

public import Plaquette.CellRide
public import Plaquette.CellBouquet
public import Plaquette.Chip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Record the ideal value of an unmarked vertex across active and inactive events. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

def Recorded (K : Double J) (r γ : ℝ) (D : Finset (Tag J)) (z : Seen (Tag J))
    (s : ℝ) (Y : Double J) (a : ℝ) : Prop :=
  ∀ F, z = some F → ∃ (G : Finset (Tag J)) (Z : Double J) (k : ℤ) (b u : ℝ),
    G ⊆ F ∧ Disjoint G D ∧ Run K r γ G.card s Z G k b ∧ |u| ≤ 1 ∧ Y = u • Z ∧ a = u*b

def event (E : Corner (Deck J) κ) (r γ : ℝ) (i : Tag J) (A : Note) (on : Bool) :=
  if on then E.op (tag i A.ink) else A.sample r γ • (1:Sq κ)

def letter (r γ : ℝ) (i : Tag J) (A : Note) (on : Bool) :=
  if on then tag i A.ink else A.sample r γ • (1:Double J)

namespace Recorded
variable {K : Double J}

theorem start (K : Double J) (r γ : ℝ) (D : Finset (Tag J)) :
    Recorded K r γ D (some ∅) 0 1 1 := by
  rintro F h
  obtain rfl := Option.some.inj h
  exact ⟨∅,1,0,1,1,Subset.rfl,by simp,by rw [card_empty]; exact .start,
    by simp,by simp,by simp⟩

theorem free (h : Recorded K r γ D z s Y₁ a) (hu : 0 ≤ u) :
    Recorded K r γ D z (s+u) (waitFor K u * Y₁) a := by
  intro F hF
  obtain ⟨G,Z,k,b,v,hg,hd,hr,hv,rfl,rfl⟩ := h F hF
  rw [add_comm,Matrix.mul_smul]
  exact ⟨G,_,k,b,v,hg,hd,hr.prepend_free hu,hv,rfl,rfl⟩

theorem pulse (h : Recorded K r γ D z s Y₁ a) (ht : Setting t q w r γ)
    (i : Tag J) (A : Note) (on : Bool) :
    Recorded K r γ D (hit D i z) s (letter r γ i A on * Y₁) (A.sample r γ*a) := by
  intro F hF
  cases z with
  | none => simp [hit] at hF
  | some R =>
    rw [hit] at hF
    split at hF
    · contradiction
    rename_i hi
    obtain rfl := Option.some.inj hF
    obtain ⟨G,Z,k,b,v,hg,hd,hr,hv,rfl,rfl⟩ := h R rfl
    simp only [mem_union,not_or] at hi
    cases on
    · rw [letter,ite_eq_right Bool.false_ne_true,Matrix.smul_mul,one_mul,smul_smul,← mul_assoc]
      refine ⟨G,Z,k,b,_,hg.trans (subset_insert ..),hd,hr,?_,rfl,rfl⟩
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (A.sample_abs ht)
    have hu : i ∉ G := fun h => hi.1 (hg h)
    rw [letter,ite_eq_left rfl,Matrix.mul_smul,mul_left_comm]
    refine ⟨insert i G,_,A.charge+k,_,v,insert_subset_insert i hg,?_,?_,hv,rfl,rfl⟩
    · simp [disjoint_insert_left,hi.2,hd]
    rw [card_insert_of_notMem hu]
    exact hr.prepend hu A

end Recorded

end Cellar
end Plaquette
