module

public import Plaquette.MolPulsePrice
public import Plaquette.MolProgressTwin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Apply the matched-edge expansion with microscopic cells, keeping inactive marked edges in the event list. -/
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

def journey (B : ℝ) (p : ℕ) := runFee (pulseFee B) 9 boxFee p
def markBase (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ) :=
  Real.exp (target J O) * sleeve J p

theorem journey_pos (B : ℝ) (p : ℕ) : 0 < journey B p :=
  run_pos boxFee_ok ..

theorem markBase_pos (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ) :
    0 < markBase J O p := by
  have := stamp_pos J p
  unfold markBase sleeve
  positivity

open scoped Matrix.Norms.Operator in
omit [DecidableEq O] in
theorem Regular.payment [Nonempty J] [Fintype E] (hP : Regular P J O δ R σ)
    (hf : ∀ v, Fresh (F v) P.p) (S : Shifts J O) {B D₀ : Finset E}
    (hz : ∀ e ∈ B, |(z e).re| ≤ 2) (ht : T ⊆ G.support B)
    (hi : Picked B G.ends T I) (hd : D₀ ⊆ B) (D : Finset E)
    (hc : Controlled (plate L) T Z (target J O) Q) (hy : Here (plate L) T Z)
    {u : ℂ} {φ : Finset E → ℂ} (hu : Fintype.card (Fock ρ) * ‖u‖ ≤ 1)
    (hφ : ∀ W ⊆ I, φ W =
      (exp (rest P L (G.support B \ T) Z +
        pulses D₀ (billRate P J S z) (actPair P G S L D) W) *
        insertions P L F (G.support B)).trace * u) :
    ‖mob φ I‖ ≤ journey P.cap P.p ^ B.card * markBase J O P.p ^ T.card * (2*δ)^I.card := by
  have eq : (G.support B \ T) ∪ T = G.support B := sdiff_union_of_subset ht
  have dis : Disjoint (G.support B \ T) T := disjoint_sdiff.symm
  have hB : G.Contains ((G.support B \ T) ∪ T) D₀ := by
    rw [eq]; exact RouteMap.sub (G.contains B) hd
  have h₀ := hP.begin hf dis hc.size G L I
  rw [eq] at h₀
  have ha : 0 ≤ sleeve J P.p := mul_nonneg (Real.exp_pos _).le (stamp_pos ..).le
  have hsmall : ∀ v, (blocked P F v).card ≤ P.p := by
    intro v
    unfold blocked stash
    exact card_image_le.trans (by simp)
  exact hP.many.bill hsmall (G.sparse B) hi hd (by norm_num : (0:ℝ) ≤ 9)
    (pulseFee_nn P.cap) (fun e he => hP.bill_limit S (hz _ (hd he)))
    (hP.step dis hc hi.2.1 hB D F S) (hP.wind hc hy dis F G I)
    boxFee_ok (Nat.cast_nonneg _) (hP.terminal hf dis hc.size G L I) ha h₀ hu hφ

end Cellar.Wire
end Mol
end Plaquette
