module

public import Plaquette.MolSparkFactor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Recover the prescribed padded generating function at unit activation. -/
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
theorem surround_one (F : V → ℕ → Tag J) (z : E → ℂ) (hd : D ⊆ B) :
    surround P G S L F B z D (enabled (G.support B)) =
    Beads.pad (fun e => ray (P.linkX O) (z e)) (fun D => packed P G S L F D z) B D := by
  have hh := RouteMap.sub (G.contains B) hd
  have hu : imageZ P G S L F (G.support B) D (enabled (G.support B)) z =
      imageZ P G S L F (G.support D) D 1 z := by
    rw [← image_enlarge P G S L F z hh,imageZ,imageZ,field_enabled P G S L z hh]
  rw [surround,hu,Beads.pad,packed]
  simp only [normConst,Beads.ray,prod_div_distrib,prod_const]
  rw [← card_sdiff_add_card_eq_card hd,pow_add,_root_.mul_inv_rev,div_eq_mul_inv]
  ring

omit [DecidableEq O] in
theorem packed_union (F : V → ℕ → Tag J) (z : E → ℂ) (hd : Disjoint (G.support D) (G.support I))
    (he : Disjoint D I) :
    packed P G S L F (D ∪ I) z = packed P G S L F D z * packed P G S L F I z := by
  have ht : G.support (D ∪ I) = G.support D ∪ G.support I := by
    simp [RouteMap.support,sites,union_biUnion]
  rw [packed,ht,image_union P G S L F z hd he (G.contains D) (G.contains I),packed,packed,
    normConst,normConst,normConst,card_union_of_disjoint he,pow_add,_root_.mul_inv_rev,div_eq_mul_inv]
  ring

omit [DecidableEq E] [DecidableEq O] in
theorem packed_empty (F : V → ℕ → Tag J) (z : E → ℂ) : packed P G S L F ∅ z = 1 := by
  have hn : (Fintype.card (Fock ρ):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [packed,image_idle,normConst,card_empty,pow_zero,inv_one,mul_one,mul_inv_cancel₀ hn]

variable {P}
omit [DecidableEq O] in
theorem Regular.turned [Nonempty J] [Fintype E] [Fintype V]
    (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (B : Finset E) (hz : band2 z) :
    Turned B G.ends
      (Beads.pad (fun e => ray (P.linkX O) (z e)) (fun D => packed P G S L F D z) B)
      R (widePrice J O P.p (P.linkX O)) (journey P.cap P.p) (markBase J O P.p) (2*δ) :=
  ⟨surround P G S L F B z,fun _ hd => surround_one P G S L F z hd,
    fun _ _ => surround_holo P G S L F B z _,fun _ hd _ hw => hP.wide_bound hf G S L hz hd hw,
    hP.thin hf G S L B hz⟩

end Cellar.Wire
end Mol
end Plaquette
