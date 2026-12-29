module

public import Plaquette.MolSparkLocal
public import Plaquette.MolSparkZero
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Factorization for disjoint supports and exact normalization on isolated vertices. -/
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

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

omit [DecidableEq O] in
theorem image_union (F : V → ℕ → Tag J) (z : E → ℂ) (hd : Disjoint A T)
    (he : Disjoint D I) (h₀ : G.Contains A D) (h₁ : G.Contains T I) :
    imageZ P G S L F (A ∪ T) (D ∪ I) 1 z =
      imageZ P G S L F A D 1 z / Fintype.card (Fock ρ) * imageZ P G S L F T I 1 z := by
  have hv := field_full P G S L z h₀
  have hu := field_full P G S L z h₁
  have hf : field P G S L 1 z (A ∪ T) (D ∪ I) =
      field P G S L 1 z A D + field P G S L 1 z T I := by
    rw [field_sum,field_sum,field_sum,sum_union hd,sum_union he,add_add_add_comm]
  have hx := insertion_here P L F A
  have hy := insertion_here P L F T
  have hm : insertions P L F (A ∪ T) = insertions P L F A * insertions P L F T :=
    (start_within P L F _).separate.union hd
  rw [imageZ,hf,Matrix.exp_add_of_commute _ _ (hv.pass hu.away hd),hm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (exp _),← (hx.pass hu.propagate.away hd).eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (exp _),
    trace_split L (hv.propagate.mul hx) (hu.propagate.mul hy).away hd]
  rfl

omit [DecidableEq E] [DecidableEq O] in
theorem image_idle (F : V → ℕ → Tag J) (z : E → ℂ) (A : Finset V) :
    imageZ P G S L F A ∅ 1 z = Fintype.card (Fock ρ) := by
  have hw : Within L A (fun _ => P.trueCell J) := fun _ _ => active_here ..
  have hx : Within L A (fun _ => exp (P.trueCell J)) := fun v hv => by
    rw [plant_exp]; exact (hw _ hv).propagate
  have hy := start_within P L F A
  have hc := (hx.mul hy).peel (Here.same (plate L) ∅).away (by simp)
  rw [mul_one,trace_one] at hc
  simp only [P.read_eq,P.read_one,prod_const_one,one_mul,map_mul] at hc
  rw [imageZ,field_sum,sum_empty,add_zero]
  simp only [node_one]
  rw [exp_pack hw.separate,insertions]
  simp only [← plant_exp]
  rw [hx.separate.mul hy.separate (fun v hv u hu hne =>
    (hx v hv).pass (hy u hu).away (by simp [hne]))]
  exact hc

omit [DecidableEq O] in
theorem image_enlarge (F : V → ℕ → Tag J) (z : E → ℂ) (hd : G.Contains A D) :
    imageZ P G S L F A D 1 z = imageZ P G S L F (G.support D) D 1 z := by
  have ht : G.support D ⊆ A := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    exact hd _ he hv
  have he := image_union P G S L F z (T:=A \ G.support D) disjoint_sdiff
    (I:=∅) (by simp) (G.contains D) (by intro _ h; simp at h)
  rwa [union_sdiff_of_subset ht,union_empty,image_idle,
    div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α:=Fock ρ))] at he

end Cellar.Wire
end Mol
end Plaquette
