module

public import Plaquette.CrownNote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two groups of labels may be permuted independently. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

open scoped Kronecker

abbrev Tag (J : Type) := Bool × J
abbrev Shuffle (J : Type) := Bool → Equiv.Perm J
def actTag (e : Shuffle J) (i : Tag J) : Tag J := (i.1, e i.1 i.2)
def actSide (σ : Equiv.Perm J) : Equiv.Perm (Config J) :=
  σ.arrowCongr (Equiv.refl Bool)
def actDeck (e : Shuffle J) : Equiv.Perm (Deck J) :=
  (actSide (e false)).prodCongr (actSide (e true))

def relabel (e : Shuffle J) : Double J ≃ₐ[ℝ] Double J :=
  reindexAlgEquiv ℝ ℝ (actDeck e)

def tag (i : Tag J) (A : Sq Bool) := wing i.1 (atLeaf i.2 A)

theorem relabel_trace (e : Shuffle J) (X : Double J) : (relabel e X).trace = X.trace :=
  Fintype.sum_equiv (actDeck e).symm _ _ (fun _ => rfl)

theorem relabel_tr (e : Shuffle J) (X : Double J) : relabel e Xᵀ = (relabel e X)ᵀ := rfl

theorem exchange_leaf (σ : Equiv.Perm J) (i : J) (A : Sq Bool) :
    reindexAlgEquiv ℝ ℝ (actSide σ) (atLeaf i A) = atLeaf (σ i) A := by
  ext a b
  change (∏ j, post i A j (a (σ j)) (b (σ j))) = ∏ j, post (σ i) A j (a j) (b j)
  exact Fintype.prod_equiv σ _ _ (fun j => by simp [post])

theorem relabel_wing (e : Shuffle J) (b : Bool) (X : Block J) :
    relabel e (wing b X) = wing b (reindexAlgEquiv ℝ ℝ (actSide (e b)) X) := by
  cases b
  · ext i j
    change X _ _ * (1:Block J) ((actSide (e true)).symm i.2) ((actSide (e true)).symm j.2) =
      X _ _ * (1:Block J) i.2 j.2
    simp [Matrix.one_apply,actDeck]
  ext i j
  change (1:Block J) ((actSide (e false)).symm i.1) ((actSide (e false)).symm j.1) * X _ _ =
    (1:Block J) i.1 j.1 * X _ _
  simp [Matrix.one_apply,actDeck]

theorem relabel_tag (e : Shuffle J) (i : Tag J) (A : Sq Bool) :
    relabel e (tag i A) = tag (actTag e i) A := by
  rw [tag,relabel_wing,exchange_leaf];rfl

theorem tag_norm (i : Tag J) (A : Sq Bool) : ‖tag i A‖ ≤ ‖A‖ :=
  (embedded_norm (wing i.1) (wing_tr _) _).trans
    (embedded_norm (atLeaf i.2) (atLeaf_tr _) _)

end Crown
end Plaquette
