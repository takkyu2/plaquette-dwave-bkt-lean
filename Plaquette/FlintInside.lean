module

public import Plaquette.FlintDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The labelled internal hopping list has no duplicates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

def tag (s t : Orb r m) := if s.1 = t.1 then if s.2.1 = t.2.1 then 0 else 1 else 2
def kind : Inside r m q → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem tags (e : Inside r m q) :
    tag (inside 0 g 1 e).1 (inside 0 g 1 e).2.1 = kind e := by
  rcases e with ⟨z,a,j|k⟩ | ⟨z,i,j,v⟩ | ⟨b,i,a,s,j,v⟩
  · simp [tag,kind,inside,face]
  · simp [tag,kind,inside,face]
  · simp [tag,kind,inside]
  have hn : nodeAlong b i.castSucc ≠ nodeAlong b i.succ :=
    fun h => (strict b i).ne (congrArg rank h)
  simp [tag,kind,inside,wire,hn]

theorem inside_inj (hm : 2*q+1 < m+1) {e f : Inside r m q}
    (he : (inside 0 g 1 e).2.2 ≠ 0) (hf : (inside 0 g 1 f).2.2 ≠ 0)
    (h₁ : (inside 0 g 1 e).1 = (inside 0 g 1 f).1)
    (h₂ : (inside 0 g 1 e).2.1 = (inside 0 g 1 f).2.1) : e = f := by
  have hh : kind e = kind f := by rw [← tags (g:=g) e,h₁,h₂,tags]
  rcases e with ⟨z,a,j⟩ | ⟨z,i,j,v⟩ | ⟨b,i,e⟩ <;>
    rcases f with ⟨z',a',j'⟩ | ⟨z',i',j',v'⟩ | ⟨b',i',f⟩ <;> cases hh
  · rcases j with j|j
    · rcases j' with j'|j'
      · simp only [inside,face,Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl,rfl,rfl⟩
        rfl
      exact (hf rfl).elim
    exact (he rfl).elim
  · simp only [inside,Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl,⟨_,rfl⟩,rfl⟩
    rcases h₂.2.1.2 with rfl
    rfl
  have hh := congrArg Prod.fst h₂
  have hw := wire_inj hm (w:=1*weak m g)
    (z:=nodeAlong b i.castSucc) (t:=nodeAlong b i.succ)
    (z':=nodeAlong b' i'.castSucc) (t':=nodeAlong b' i'.succ) (a:=e) (b:=f) h₁ h₂
  rcases fine_inj (i:=i) (j:=i') (a:=b) (b:=b') hh with ⟨rfl,rfl⟩
  rw [hw]

end Flint
end Plaquette
