module

public import Plaquette.FlintInside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Every active unoriented electron hopping occurs exactly once, including across a seam. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

theorem unique (hm : 2*q+1 < m+1) {e f : Site n × Label r m q}
    (he : (edge g e).2.2 ≠ 0) (hf : (edge g f).2.2 ≠ 0)
    (hd : ((edge g e).1 = (edge g f).1 ∧ (edge g e).2.1 = (edge g f).2.1) ∨
      ((edge g e).1 = (edge g f).2.1 ∧ (edge g e).2.1 = (edge g f).1)) : e = f := by
  rcases e with ⟨x,i|⟨a,i⟩⟩ <;> rcases f with ⟨y,j|⟨b,j⟩⟩
  · rcases hd with ⟨h,h'⟩|⟨h,h'⟩
    · have hx : x = y := congrArg Prod.fst h
      have hi := inside_inj hm (e:=i) (f:=j) (g:=g) he hf
        (congrArg Prod.snd h) (congrArg Prod.snd h')
      rw [hi,hx]
    have hi := oriented (g:=g) i he
    have hk : (inside 0 g 1 i).1 = (inside 0 g 1 j).2.1 := congrArg Prod.snd h
    have hl : (inside 0 g 1 i).2.1 = (inside 0 g 1 j).1 := congrArg Prod.snd h'
    rw [hk,hl] at hi
    exact (no_return hi (oriented (g:=g) j hf)).elim
  · exfalso
    apply tip_ne (y,b)
    rcases hd with ⟨h,k⟩|⟨h,k⟩
    · exact (congrArg Prod.fst k).symm.trans (congrArg Prod.fst h)
    exact (congrArg Prod.fst h).symm.trans (congrArg Prod.fst k)
  · exfalso
    apply tip_ne (x,a)
    rcases hd with ⟨h,k⟩|⟨h,k⟩ <;>
      exact (congrArg Prod.fst k).trans (congrArg Prod.fst h).symm
  rcases hd with ⟨h,k⟩|⟨h,k⟩
  · have ht : (x,a) = (y,b) :=
      ordered_bond (e:=(x,a)) (f:=(y,b)) (show x = y from congrArg Prod.fst h)
        (show x+step a = y+step b from congrArg Prod.fst k)
    rcases Prod.mk.inj ht with ⟨rfl,rfl⟩
    have hs := wire_inj hm (w:=1*weak m g)
      (z:=wallAlong r a) (t:=none) (z':=wallAlong r a) (t':=none) (a:=i) (b:=j)
      (congrArg Prod.snd h) (congrArg Prod.snd k)
    rw [hs]
  exact (reverse_impossible (x,a) (y,b) (congrArg Prod.fst h) (congrArg Prod.fst k)).elim

end Flint
end Plaquette
