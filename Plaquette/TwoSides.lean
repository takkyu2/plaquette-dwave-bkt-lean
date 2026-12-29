module

public import Plaquette.Covar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Reflection symmetry and positivity of the polarization on any disjoint mirrored pair. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


abbrev Profile (n d : ℕ) := Grid n d → ℝ
variable {Q : Profile n d → ℝ}

def Exchange (a : Fin n) (b : Cycle d) (f g : Profile n d) :=
  f ∘ cells a b false = g ∘ cells a b true ∧ f ∘ cells a b true = g ∘ cells a b false

def Opposed (a : Fin n) (b : Cycle d) (f g : Profile n d) :=
  f ∘ cells a b false = g ∘ cells a b true ∧ f ∘ cells a b true = 0 ∧ g ∘ cells a b false = 0

structure Reflections (Q : Profile n d → ℝ)  : Prop extends Regular Q where
  turn : ∀ a b f g, Exchange a b f g → Q f = Q g
  pos : ∀ a b f g, Opposed a b f g → 0 ≤ cov Q f g

variable {a : Fin n} {b : Cycle d} {f g v w : Profile n d}

theorem Opposed.plus (h : Opposed a b f g) (h' : Opposed a b v w) :
    Opposed a b (f+v) (g+w) := by
  unfold Opposed
  change f ∘ _ + v ∘ _ = g ∘ _ + w ∘ _ ∧ f ∘ _ + v ∘ _ = 0 ∧ g ∘ _ + w ∘ _ = 0
  rw [h.1,h'.1,h.2.1,h.2.2,h'.2.1,h'.2.2,add_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem Opposed.exchange (h : Opposed a b f g) : Exchange a b f g :=
  ⟨h.1,h.2.1.trans h.2.2.symm⟩

theorem Exchange.plus (h : Exchange a b f g) (h' : Exchange a b v w) :
    Exchange a b (f+v) (g+w) :=
  ⟨congrArg₂ (·+·) h.1 h'.1,congrArg₂ (·+·) h.2 h'.2⟩

theorem Exchange.swap (h : Exchange a b f g) : Exchange a b g f :=
  ⟨h.2.symm,h.1.symm⟩

theorem Reflections.rotate (hr : Reflections Q) (h : Exchange a b f g) (h' : Exchange a b v w) :
    cov Q f v = cov Q g w := by
  linarith only [hr.plus f v,hr.plus g w,hr.turn _ _ _ _ (h.plus h'),
    hr.turn _ _ _ _ h,hr.turn _ _ _ _ h']

theorem Opposed.panel (h : Opposed a b f g) :
    Panel (cells a b) (Surface.rim d) (f-g) (f+g) (-(f+g)) 0 := by
  have hm : (f+g) ∘ cells a b false = (f+g) ∘ cells a b true := (h.exchange.plus h.exchange.swap).1.trans
    (by rw [add_comm g f])
  refine ⟨hm,congrArg Neg.neg hm.symm,0,?_,?_,?_⟩
  · intro t; simp
  · change f ∘ _ - g ∘ _ = (f ∘ _ + g ∘ _) + 0
    rw [h.2.2,sub_zero,add_zero,add_zero]
  · change f ∘ _ - g ∘ _ = -(f ∘ _ + g ∘ _) - 0
    rw [h.2.1,zero_sub,zero_add,sub_zero]

theorem actual_reflect (hd : 0 < d) (hn : 64 + 2*n ≤ 70) (he : Even d)
    {g β : ℝ} {N : ℕ} (hg : 0 < g) (hβ : 80*N ≤ β) (hN : 0 < N) :
    Reflections (responseQ hd hn g β N) := by
  have hk := regular hd hn g β N
  refine ⟨hk,fun a b f w h => response_reflect a b hd hn he hg hβ f w h.1 h.2,?_⟩
  intro a b f w h
  have hp := response_fold a b hd hn he hg hβ (by norm_num) hN h.panel
  rw [hk.neg] at hp
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,mul_zero] at hp
  rw [cov]
  linarith only [hp]
end Layer


end Crystal
end Plaquette
