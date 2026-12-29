module

public import Plaquette.MolLinePerm
public import Plaquette.MolLineAdjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport the uncharged part of the generator and the full product of insertions. -/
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

open Polymer
variable (B₀ : Rig V J ρ) (τ : Equiv.Perm V)

theorem perm_pack {H Z : V → Sq κ} (A : Finset V) (W : Signed κ κ)
    (hs : ∀ A, Separate A H) (ht : ∀ A, Separate A Z)
    (he : ∀ v, W.push (H v) = Z (τ v)) :
    W.push (pack A H) = pack (τ.finsetCongr A) Z := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert v A hv ih =>
    have ha : τ.finsetCongr (insert v A) = insert (τ v) (τ.finsetCongr A) := map_insert ..
    rw [(hs _).insert_head hv,map_mul,ih,he,ha,(ht _).insert_head (mt (pass_mem ..).mp hv)]

theorem perm_source (P : Tuning) (A : Finset V) (f₀ : ℕ → Tag J) :
    (swapBasis B₀ τ).push (sourceBlock P B₀.toEmbedding (fun _ => f₀) A) =
      sourceBlock P B₀.toEmbedding (fun _ => f₀) (τ.finsetCongr A) := by
  rw [source_real,source_real,map_smul,show (τ.finsetCongr A).card=A.card from card_map _]
  refine congrArg (_ • ·) (perm_pack τ A (swapBasis B₀ τ)
    (together_fixed P _ (fun _ => f₀)).sep (together_fixed P _ (fun _ => f₀)).sep ?_)
  intro v
  rw [together,← embed_insert,perm_cell,embed_insert]; rfl

omit [DecidableEq V] [DecidableEq E] [DecidableEq O] in
theorem perm_base (P : Tuning) (S : Shifts J O) (π : Equiv.Perm E)
    (A : Finset V) (D : Finset E) :
    (swapBasis B₀ τ).push (baseOp P B₀.toEmbedding S A D) =
      baseOp P B₀.toEmbedding S (τ.finsetCongr A) (π.finsetCongr D) := by
  simp only [baseOp,map_add,map_smul,map_one,map_sum,pass_sum,perm_cell]

theorem forward_tr (D F : Rep κ) : (forward D F)ᵀ = forward F D := by
  simp only [forward,transpose_sum,shaft,transpose_smul,transpose_mul,← Rep.tr,Mol.field,arm_tr,Bool.not_true,Bool.not_false]
end Cellar.Wire
end Mol
end Plaquette
