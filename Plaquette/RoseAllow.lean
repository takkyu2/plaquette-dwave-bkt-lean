module

public import Plaquette.RoseUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Costs of a finite family of split bilinears, with separate block supports. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {I J κ C α τ : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype τ] [DecidableEq τ]
    {H : α → Sq τ} {l : List α} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J} {Z : ℝ}

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}
variable {S R : Type} [Fintype S] [Fintype R] {N Q : ℝ}
    {X Y : S × R → Line E} {O : Block S J} {φ : Form J} {L : S → E → Prop}

structure Allows (p : Bool → I → J) (j : E → I) (φ : Form J)
    (q Q N : ℝ) (V : E → Prop) (u : Line E) : Prop where
  localize : ∀ i, u i ≠ 0 → V i
  cost : ∑ i, (u i)^2*q^2 ≤ Q
  size : φ (stamp p j u u) ≤ N

structure Kit (p : Bool → I → J) (j : E → I) (φ : Form J)
    (q Q N : ℝ) (L : S → E → Prop) (X Y : S × R → Line E) (O : Block S J) : Prop where
  separates : ∀ s t i, L s i → L t i → s = t
  left : ∀ i, Allows p j φ q Q N (L i.1) (X i)
  right : ∀ i, Allows p j φ q Q N (L i.1) (Y i)
  split : ∀ s, O s = ∑ r, stamp p j (X (s,r)) (Y (s,r))

omit [DecidableEq I] [Fintype I] [Fintype J]

omit [Fintype S] in
theorem Kit.bound (h : Kit p j φ q Q N L X Y O) (hs : Signals l f q)
    (i k : S × R) [DecidableEq S] (n : ℕ) (hn : 0 < n) :
    ‖liftR (shift (press l f (X i) n) (press l f (Y k) n))‖ ≤
      if i.1 = k.1 then 2*Q else 0 := by
  split
  · exact (shift_bound hs hn _ _).trans
      ((add_le_add (h.left i).cost (h.right k).cost).trans_eq (two_mul _).symm)
  · rename_i hd
    have he (e : E) : X i e * Y k e = 0 := by
      by_contra hh
      exact hd (h.separates _ _ e ((h.left i).localize _ (left_ne_zero_of_mul hh))
        ((h.right k).localize _ (right_ne_zero_of_mul hh)))
    rw [shift_disjoint hs hn he,show liftR (0 : Sq (Paths C (subdivide n l))) = 0 from by
      ext; simp,norm_zero]

omit [DecidableEq E] in
theorem Kit.whole (h : Kit p j φ q Q N L X Y O) :
    (∑ s, O s) = ∑ i, stamp p j (X i) (Y i) := by
  simp only [Fintype.sum_prod_type,h.split]

end Rose
end Surface
end Plaquette
