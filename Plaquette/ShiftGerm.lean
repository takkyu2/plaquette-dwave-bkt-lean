module

public import Plaquette.GramCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! First and second derivatives under a change of boundary weights. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

def SameSum (p : J → I) (h : I → ℝ) (w : J → ℝ) :=
  ∀ a : I → ℝ, ∑ i, h i * a i = ∑ j, w j * a (p j)

def combine (u : I → ℝ) (X : I → H → ℝ) := ∑ i, u i • X i

omit [Fintype H] in
theorem combine_add (u v : I → ℝ) (X : I → H → ℝ) :
    combine (u+v) X = combine u X + combine v X := by
  simp [combine,add_smul,sum_add_distrib]

omit [Fintype H] in
theorem combine_neg (u : I → ℝ) (X : I → H → ℝ) :
    combine (-u) X = -combine u X := by simp [combine]

variable {p : J → I} {h : I → ℝ} {w : J → ℝ}

omit [Fintype H] in
theorem SameSum.eq (he : SameSum p h w) (X : I → H → ℝ) :
    combine h X = combine w (X ∘ p) := by
  funext z; simpa [combine,Finset.sum_apply] using he (fun i => X i z)

def operatorSum (w : J → ℝ) (L : J → Sq H) := ∑ i, w i • L i

theorem SameSum.action (he : SameSum p h w) (L : J → Sq H)
    (X : I → H → ℝ) (v : H → ℝ) (hx : ∀ j, X (p j) = L j *ᵥ v) :
    combine h X = operatorSum w L *ᵥ v := by
  rw [he.eq,operatorSum,sum_mulVec]
  exact sum_congr rfl fun _ _ => by rw [Function.comp_apply,hx,smul_mulVec]

def together (u v : I → ℝ) (B : I → I → H → ℝ) :=
  combine u fun i => combine v (B i)

omit [Fintype H] in
theorem together_swap {B : I → I → H → ℝ} (hb : ∀ i j, B i j = B j i)
    (u v : I → ℝ) : together u v B = together v u B := by
  simp only [together,combine,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hb i j,smul_comm]

omit [Fintype H] in
theorem together_add (u v r : I → ℝ) (B : I → I → H → ℝ) :
    together (u+v) r B = together u r B + together v r B := combine_add _ _ _

def germOf (v : H → ℝ) (X : I → H → ℝ) (B : I → I → H → ℝ) (u : I → ℝ) : Germ H :=
  ⟨v,combine u X,together u u B⟩

structure Represents (v : H → ℝ) (X : I → H → ℝ) (B : I → I → H → ℝ)
    (h : I → ℝ) (R : Sq H) : Prop where
  first : combine h X = R *ᵥ v
  second : ∀ u, together h u B = R *ᵥ combine u X

variable {v : H → ℝ} {X : I → H → ℝ} {B : I → I → H → ℝ} {R : Sq H}

theorem represents (he : SameSum p h w) (L : J → Sq H)
    (hx : ∀ j, X (p j) = L j *ᵥ v) (hb : ∀ j i, B (p j) i = L j *ᵥ X i) :
    Represents v X B h (operatorSum w L) := by
  refine ⟨he.action L _ _ hx,fun u => he.action L _ _ ?_⟩
  intro j
  simp only [combine,hb,mulVec_sum,mulVec_smul]

theorem Represents.neg (hr : Represents v X B h R) : Represents v X B (-h) (-R) := by
  constructor
  · rw [combine_neg,hr.first,neg_mulVec]
  intro u
  rw [neg_mulVec,← hr.second,together,together,combine_neg]

theorem Represents.shift (hr : Represents v X B h R) (hb : ∀ i j, B i j = B j i)
    (u : I → ℝ) : germOf v X B (u+h) = (germOf v X B u).turnBy R := by
  apply congrArg₂ (Germ.mk v)
  · rw [combine_add,hr.first]; rfl
  rw [together_add,together_swap hb u,together_add,hr.second,hr.second,combine_add,
    mulVec_add,hr.first,two_smul]
  abel

end Surface
end Plaquette
