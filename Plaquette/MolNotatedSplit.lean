module

public import Plaquette.MolNotated
public import Plaquette.GateChain
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Disjoint edge traces give disjoint current weights, including zero modes. -/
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

open Harmonic
variable (F : V → ℕ → Tag J)

open Seed.Coat
variable [Fintype E]
omit [DecidableEq O] in
theorem extract_empty : extract P G S L F ∅ 0 = 1 := by
  have hc := extract_laurent P G S L F ∅
  obtain ⟨b,hb,he⟩ := read_const (E:=E) 1
  have hu : packed P G S L F ∅ = fun _ => 1 := funext fun z => packed_empty P G S L F z
  rw [hu] at hc
  have ht := congrFun (hc.unique hb.series) 0
  specialize he 0
  simp only [show cut (∅:Finset E) (0:Freq E) = 0 by funext; simp [Seed.Coat.cut]] at he
  exact Complex.ofReal_inj.mp (ht.trans (he.trans Complex.ofReal_one.symm))

omit [DecidableEq O] in
theorem extract_split (hd : Disjoint (G.support D) (G.support I))
    (he : Disjoint D I) {i j : Freq E} (hi : On D i) (hj : On I j) :
    extract P G S L F (D ∪ I) (i+j) = extract P G S L F D i * extract P G S L F I j := by
  have hd' := extract_local P G S L F D
  have hi' := extract_local P G S L F I
  have h := extract_laurent P G S L F (D ∪ I)
  rw [show packed P G S L F (D ∪ I) =
    fun z => packed P G S L F D z * packed P G S L F I z from
      funext fun z => packed_union P G S L F z hd he] at h
  have h₁ : On (D∪I) (i+j) := fun u hu => by
    simp [hi u (fun k => hu (mem_union_left _ k)), hj u (fun k => hu (mem_union_right _ k))]
  have h₂ := congrFun (h.unique (hd'.mul hi').series) (i+j)
  rw [hd'.separate hi' he h₁,(cut_pair he hi hj).1,(cut_pair he hi hj).2] at h₂
  exact Complex.ofReal_inj.mp (h₂.trans (Complex.ofReal_mul ..).symm)

end Cellar.Wire
end Mol
end Plaquette
