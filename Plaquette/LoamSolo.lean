module

public import Plaquette.LoamPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Local comparison of the integrated terms and the new isolated contributions. -/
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

variable {α : Type} {A B E : Finset α} {H : Contact α} {w u : α → ℂ} {K : ℕ}

variable {L Y' : α → Label n} {p q f g : α → Packet n} {F : Finset α}


theorem term_link (he : 0 ≤ ε) (hm : 1 ≤ M)
    (hd : ∀ x ∈ A, ∀ y ∈ A, ¬H.hit x y → Far (apart j) (Y' x) (Y' y))
    (hp : ∀ x ∈ A, Link s h t ε j (Y' x) (p x) (q x) M) :
    Link s h t ε j (region Y' A) (term H p A) (term H q A) ((2*M)^A.card) := by
  have hh := zero_le_one.trans hm
  unfold term
  split
  · rename_i hf
    exact Link.prod he hp fun _ hx _ hy hxy => hd _ hx _ hy fun h => hxy (hf _ hx _ hy h)
  exact (Link.zero ..).mono he (by positivity)

variable [DecidableEq α]

theorem survivor_link (he : 0 ≤ ε) (hm : 1 ≤ M) (hj : j ≤ k) (ha : A ⊆ E)
    (hl : ∀ x ∈ E, Y' x ⊆ L x)
    (hp : ∀ x ∈ E, Link s h t ε j (Y' x) (p x) (q x) M)
    (hf : ∀ x ∈ E, Link s h t ε k (Y' x) (f x) (g x) M) :
    Link s h t ε k (region Y' A) (survivors j k L p f A) (survivors j k L q g A)
      (2*(2*M)^A.card) := by
  let G := mid k L
  have far (x : α) (hx : x ∈ E) (y : α) (hy : y ∈ E) {d : ℕ} (e : ¬(graph d L).hit x y) :
      Far d (Y' x) (Y' y) := far_sub (no_hit e) (hl _ hx) (hl _ hy)
  have hs := (solo_sub G A).trans ha
  have hr := (rest_sub G A).trans ha
  have hv := solo_rest G A
  have hu := Link.prod he (A:=solo G A) (fun _ hx => hf _ (hs hx))
    (fun x hx y hy hn => far x (hs hx) y (hs hy) fun e => hn (fits_solo G A _ hx _ hy e))
  have ht := (term_link (A:=rest G A) (H:=graph (reach j) L) he hm
    (fun _ hx _ hy e => (far _ (hr hx) _ (hr hy) e).le (reach_apart j))
    (fun _ hx => hp _ (hr hx))).heat hj
  have hc := hu.times ht (far_parts fun x hx y hy => far x (hs hx) y (hr hy) (hv _ hx _ hy))
  have hh : solo G A ∪ rest G A = A := union_sdiff_of_subset (solo_sub ..)
  rw [← region_union,hh,mul_assoc,← pow_add,← card_union_of_disjoint hv.disjoint,hh] at hc
  exact hc

end Loam
end Coarse
end Plaquette
