module

public import Plaquette.ArcList
public import Plaquette.TwoSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The transverse sum costs at worst the sum of its one-line contact terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable {Q : Profile n d → ℝ} (h : Reflections Q) {a : Fin n}
include h

theorem band_bound (u : Cycle d → Profile n d)
    (hu : ∀ b i, Opposed a b (u (ahead b i)) (u (Crystal.back b i))) :
    (∑ z, Q (u z)) ≤ Q (∑ z, u z) := by
  rw [h.all]
  have he : ∑ z, Q (u z) = ∑ z, cov Q (u z) (u z) := by simp only [h.self]
  rw [he]
  apply arc_bound (fun z w => cov Q (u z) (u w))
    (fun b j => h.pos _ _ _ _ (hu b j))
  intro b j
  have ht := h.pos _ _ _ _ ((hu b j.castSucc).plus (hu b j.succ))
  rw [h.both,h.rotate (hu b j.castSucc).exchange (hu b j.succ).exchange.swap,
    h.symm (u (Crystal.back _ _)) (u (ahead _ _))] at ht
  linarith only [ht]

omit h

def stripAt (a : Fin n) (z : Cycle d) (f : Profile n d) (x : Grid n d) :=
  if x a = z then f x else 0

def Invariant (a : Fin n) (f : Profile n d) :=
  ∀ x y : Grid n d, (∀ i, i ≠ a → x i = y i) → f x = f y

theorem Invariant.strip {f : Profile n d} {c : Fin n} (hf : Invariant a f)
    (h : c ≠ a) (z : Cycle d) : Invariant a (stripAt c z f) := by
  intro x y he
  rw [stripAt,stripAt,he c h,hf x y he]

theorem Invariant.mirror {f : Profile n d} (hf : Invariant a f) (b : Cycle d) (i : Fin (d+1)) :
    Opposed a b (stripAt a (ahead b i) f) (stripAt a (Crystal.back b i) f) := by
  have he (j : Fin (d+1)) (t : Crystal.Slice a d) :
      f (cell a (ahead b j) t) = f (cell a (Crystal.back b j) t) :=
    hf _ _ fun k hk => by rw [cell_idx _ _ _ hk,cell_idx _ _ _ hk]
  have ha : Function.Injective (ahead b) := fun _ _ e => Sum.inl.inj
    (halves_inj b (a₁ := .inl _) (a₂ := .inl _) e)
  have hb : Function.Injective (Crystal.back b) := fun _ _ e => Sum.inr.inj
    (halves_inj b (a₁ := .inr _) (a₂ := .inr _) e)
  refine ⟨?_,?_,?_⟩ <;> funext p <;>
    simp only [Function.comp_apply,stripAt,cells,Bool.false_eq_true,ite_false,ite_true,
      cell_ax,Pi.zero_apply]
  · simp only [ha.eq_iff,hb.eq_iff,he]
  · exact ite_eq_right (Crystal.separate b _ _).symm
  · exact ite_eq_right (Crystal.separate b _ _)

include h in
theorem split_lower (a : Fin n) {f : Profile n d} (hf : Invariant a f) :
    (∑ z, Q (stripAt a z f)) ≤ Q f := by
  have hh := band_bound h (fun z => stripAt a z f) hf.mirror
  have he : (∑ z, stripAt a z f) = f := by
    funext x; simp [stripAt]
  rwa [he] at hh
end Layer


end Crystal
end Plaquette
