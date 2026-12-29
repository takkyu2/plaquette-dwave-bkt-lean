module

public import Plaquette.PrismThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Diagonal equality and absence of longitudinal fields for the exact, untruncated inverse. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def weave {K : Op Orb} (p : Clean K) (x y : Vec) (r a f m n : Bool) :=
  resol p.symm (emit x y r a f) (emit x y r m n)
def baseline {K : Op Orb} (p : Clean K) (x y : Vec) (r i : Bool) :=
  weave p x y r false i false i

def planar {K : Op Orb} (p : Clean K) (x y : Vec) (r : Bool) :=
  2 * weave p x y r true false false true
def vertical {K : Op Orb} (p : Clean K) (x y : Vec) (r : Bool) :=
  2 * (baseline p x y r true - baseline p x y r false)

def pool (l : Forms) (x y : Vec) (D : Reading → ℝ) :=
  applyAll l (fun W => D (read x y W))

theorem apply_congr {K : Op Orb} {l : Forms} (h : Positive K l)
    {f g : Op Orb → ℝ} (e : ∀ W, FunctionOf K W → f W = g W) :
    applyAll l f = applyAll l g := by
  unfold applyAll
  congr 1
  apply List.map_congr_left
  intro d a
  rw [e _ (h d a).2]

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)

def Reports (l : Forms) : Prop :=
  ∀ (r a f m n : Bool), weave (clean_of u) x y r a f m n = pool l x y (table r a f m n)

theorem reports : ∃ l : Forms, Positive (energy (h U d μ t α) E) l ∧ Reports u l := by
  obtain ⟨l,s,t⟩ := (clean_of u).separated
  refine ⟨l,s,fun r a f m n => ?_⟩
  rw [weave,t _ _ (high u r a f),pool]
  exact apply_congr s fun W w => three u w r a f m n

theorem exact_table (r a f m n : Bool) :
    weave (clean_of u) x y r a f m n =
      if a = m ∧ f = n then
        if a = f then baseline (clean_of u) x y r false else baseline (clean_of u) x y r true
      else if a = n ∧ f = m then planar (clean_of u) x y r / 2 else 0 := by
  obtain ⟨l,_,q⟩ := reports u
  have e : pool l x y (fun _ => 0) = 0 := by
    simp [pool,applyAll]
  have v (a f m n) := q r a f m n
  have eq (a f m n : Bool) : table r a f m n = fun D =>
      if a = m ∧ f = n then if a = f then aligned r D else opposed r D
      else if a = n ∧ f = m then tunnel r D else 0 := rfl
  cases a <;> cases f <;> cases m <;> cases n <;>
    simp [baseline,planar,v,eq,e]

end Prism

end Seven
end Plaquette
