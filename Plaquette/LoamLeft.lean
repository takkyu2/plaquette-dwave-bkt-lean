module

public import Plaquette.LoamOffers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bound the new residual at its original position. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {E : Background n} {F : Batch n}
    (a : D.CanLift s h j) (a' : E.CanLift s h j)
    (c : Budget s h j k (D.tilted s h j k v G))
    (c' : Budget s h j k (E.tilted s h j k v F))
    (p : Patch s h t ε j k D E o d)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (hj : j ≤ k) (hm : 1 ≤ M)


def feeStep (d : ℕ) (M : ℝ) := M + 2*M*1 + area d*1
theorem feeStep_ge (d : ℕ) (hm : 1 ≤ M) : M ≤ feeStep d M := by
  unfold feeStep
  linarith [Nat.cast_nonneg (α:=ℝ) (area d)]

include a a' c c' p he hu hh hj hm in
theorem remains (hx : X ∈ labels n j) (hs : X ⊆ square o d)
    (hg : Link s (h/4) t ε j X (G X) (F X) M) :
    Link s (h/4) t ε k X ((D.tilted s h j k v G).left j k X)
      ((E.tilted s h j k v F).left j k X) (feeStep d M) := by
  have ht := coins c p he hh hj hm hx hs hg
  have hv := (hg.heat hj).sub ((Link.unit he s (h/4) t k X).scale ht)
  have hZ (p : Plan n) (i : Site n) (_ : i ∈ univ) (hi : i ∉ X) :
      funded j p.give X i = 0 := by simp [funded,valid,hi]
  exact hv.sub (Link.trim he zero_le_one ((card_le_card hs).trans (area_le o d)) univ
    (hZ _) (hZ _) fun i _ hi =>
      (offers a a' c c' p he hu hh hx hs i).larger (singleton_subset_iff.mpr hi))

def Nearby (s h t ε : ℝ) (j : ℕ) (G F : Batch n) (o : Site n) (d : ℕ) (M : ℝ) :=
  ∀ X ∈ labels n j, X ⊆ square o d → Link s (h/4) t ε j X (G X) (F X) M

end Loam
end Coarse
end Plaquette
