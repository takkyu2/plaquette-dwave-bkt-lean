module

public import Plaquette.SpinTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The symmetric polarization of the physical four-point response. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable {X Y : Type}

def cov (Q : (X → ℝ) → ℝ) (f v : X → ℝ) := (Q (f+v)-Q (f-v))/4

structure Regular (Q : (X → ℝ) → ℝ) : Prop where
  add : ∀ f v w, cov Q (f+v) w = cov Q f w + cov Q v w
  scale : ∀ (t : ℝ) f v, cov Q (t • f) v = t * cov Q f v
  symm : ∀ f v, cov Q f v = cov Q v f
  self : ∀ f, cov Q f f = Q f

variable [Fintype Y] (K : Y → Y → ℝ)

def sym (K : Y → Y → ℝ) (f v : Y → ℝ) :=
  ∑ i, ∑ j, (f i*v j + v i*f j)*K i j/2

theorem polar (f v : Y → ℝ) : cov (formOf K) f v = sym K f v := by
  simp only [cov,formOf,Pi.add_apply,Pi.sub_apply,sym,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem regular_pull {π : (X → ℝ) → Y → ℝ}
    (ha : ∀ f v, π (f+v) = π f + π v) (hs : ∀ (t : ℝ) f, π (t • f) = t • π f) :
    Regular (fun f => formOf K (π f)) := by
  have hb (f v) : π (f-v) = π f - π v := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ v,ha,hs,neg_one_smul,sub_eq_add_neg]
  have hp (f v) : cov (fun f => formOf K (π f)) f v = sym K (π f) (π v) := by
    rw [← polar,cov,cov,ha,hb]
  constructor
  · intro f v w
    simp only [hp,ha,sym,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro t f v
    simp only [hp,hs,sym,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro f v
    simp only [hp,sym]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro f
    rw [hp,sym,formOf]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem regular (hd : 0 < d) (hn : 64 + 2*n ≤ 70) (g β : ℝ) (N : ℕ) :
    Regular (responseQ hd hn g β N) := by
  rw [show responseQ hd hn g β N =
    (fun f => formOf ((network hd hn).averaged g β N) (squareWeight 64 f))
    from funext (combined_form hd hn g β N)]
  apply regular_pull
  · intro f v; funext i; simp [squareWeight,add_div]
  · intro t f; funext i; simp [squareWeight,mul_div_assoc]

namespace Regular
variable {Q : (X → ℝ) → ℝ} (h : Regular Q)
include h

theorem plus (f v : X → ℝ) : Q (f+v) = Q f + Q v + 2*cov Q f v := by
  rw [← h.self,h.add,h.symm f (f+v),h.add,h.symm v (f+v),h.add,h.symm v f,h.self,h.self]
  ring

theorem minus (f v : X → ℝ) : Q (f-v) = Q f + Q v - 2*cov Q f v := by
  unfold cov
  linarith only [show Q (f+v) = Q f + Q v + 2*((Q (f+v)-Q (f-v))/4) from h.plus f v]

theorem neg (f : X → ℝ) : Q (-f) = Q f := by
  have he (x : X → ℝ) : cov Q (-f) x = -cov Q f x := by rw [← neg_one_smul ℝ f,h.scale,neg_one_mul]
  rw [← h.self,he,h.symm,he,neg_neg,h.self]

theorem smul (t : ℝ) (f : X → ℝ) : Q (t • f) = t^2 * Q f := by
  rw [← h.self,h.scale,h.symm,h.scale,h.self,pow_two,mul_assoc]

theorem both (f v w z : X → ℝ) :
    cov Q (f+v) (w+z) = cov Q f w + cov Q f z + (cov Q v w + cov Q v z) := by
  rw [h.add,h.symm f,h.symm v,h.add,h.add,h.symm w f,h.symm z f,h.symm w v,h.symm z v]

theorem sum (w : Y → X → ℝ) (f : X → ℝ) :
    cov Q (∑ i, w i) f = ∑ i, cov Q (w i) f := by
  suffices ∀ s : Finset Y, cov Q (∑ i ∈ s, w i) f = ∑ i ∈ s, cov Q (w i) f from this _
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    have he := h.scale 0 0 f
    simpa using he
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,h.add,ih]

theorem all (w : Y → X → ℝ) : Q (∑ i, w i) = ∑ i, ∑ j, cov Q (w i) (w j) := by
  rw [← h.self,h.sum]
  exact sum_congr rfl fun i _ => by rw [h.symm,h.sum]; exact sum_congr rfl fun _ _ => h.symm _ _

end Regular
end Layer


end Crystal
end Plaquette
