module

public import Plaquette.PrismMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The six scalar enclosures imply strict signs and quantitative anisotropy bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

structure Couplings where
  J : ℝ
  j : ℝ
  v : ℝ
  w : ℝ
  scale : 66.5 < J ∧ J < 69.7
  pair : 0.004 < j ∧ j < 0.051
  length : 1.10 < v ∧ v < 1.25
  stagger : 0.01 < w ∧ w < 0.11

namespace Couplings
variable (P : Couplings)
def Jw (r : Bool) := P.J * (if r then 1 + P.j else 1 - P.j)
def Zw (r : Bool) := P.J * (if r then P.v + P.w else P.v - P.w)

theorem window :
    (56 < P.J ∧ P.J < 200) ∧ (0 ≤ P.j ∧ P.j < 0.15) ∧
    (0 ≤ P.v ∧ P.v < 1.30) ∧ (0 ≤ P.w ∧ P.w < 0.20) := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> linarith only [P.scale.1,P.scale.2]
  · constructor <;> linarith only [P.pair.1,P.pair.2]
  · constructor <;> linarith only [P.length.1,P.length.2]
  · constructor <;> linarith only [P.stagger.1,P.stagger.2]

theorem pos : 0 < P.J := by linarith only [P.scale.1]

end Couplings

theorem enclose_rates (X : Bool → Fin 3 → ℝ)
    (h : ∀ r i, |X r i - centers r i| ≤ 0.76) :
    ∃ P : Couplings, (∀ r, P.Jw r = 2 * X r 2) ∧
       (∀ r, P.Zw r = 2 * (X r 1 - X r 0)) := by
  let J := X true 2 + X false 2
  let jJ := X true 2 - X false 2
  let vJ := X true 1 - X true 0 + (X false 1 - X false 0)
  let wJ := X true 1 - X true 0 - (X false 1 - X false 0)
  obtain ⟨a,b⟩ := abs_le.mp (h false 0)
  obtain ⟨c,d⟩ := abs_le.mp (h false 1)
  obtain ⟨e,f⟩ := abs_le.mp (h false 2)
  obtain ⟨p,q⟩ := abs_le.mp (h true 0)
  obtain ⟨l,m⟩ := abs_le.mp (h true 1)
  obtain ⟨s,t⟩ := abs_le.mp (h true 2)
  norm_num [centers] at a b c d e f p q l m s t
  have k : 66.5 < J ∧ J < 69.7 := by
    unfold J
    constructor <;> linarith only [e,f,s,t]
  have jpos : 0 < J := by linarith only [k.1]
  have h₁ : 0.004 < jJ/J ∧ jJ/J < 0.051 := by
    rw [lt_div_iff₀ jpos,div_lt_iff₀ jpos]
    unfold J jJ
    constructor <;> linarith only [e,f,s,t]
  have h₂ : 1.10 < vJ/J ∧ vJ/J < 1.25 := by
    rw [lt_div_iff₀ jpos,div_lt_iff₀ jpos]
    unfold J vJ
    constructor <;> linarith only [a,b,c,d,e,f,p,q,l,m,s,t]
  have h₃ : 0.01 < wJ/J ∧ wJ/J < 0.11 := by
    rw [lt_div_iff₀ jpos,div_lt_iff₀ jpos]
    unfold J wJ
    constructor <;> linarith only [a,b,c,d,e,f,p,q,l,m,s,t]
  have cancel (x : ℝ) : J * (x/J) = x := by rw [mul_comm,div_mul_cancel₀ _ jpos.ne']
  refine ⟨⟨J,jJ/J,vJ/J,wJ/J,k,h₁,h₂,h₃⟩,fun r => ?_,fun r => ?_⟩
  all_goals
    cases r <;> simp [Couplings.Jw,Couplings.Zw,mul_add,mul_sub,
      cancel] <;> dsimp only [J,jJ,vJ,wJ] <;> ring

end Prism

end Seven
end Plaquette
