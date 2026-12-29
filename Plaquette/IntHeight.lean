module

public import Plaquette.BondField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! If the transverse field is integral then so are all height differences. Fixing a root removes the constant gauge. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def Zed (x : ℝ) := ∃ z : ℤ, (z:ℝ) = x
def Whole (J : Flow n) := ∀ a x, Zed (J a x)
abbrev Pinned (n : ℕ) := {h : Site n → ℤ // h 0 = 0}
def castH (h : Pinned n) : Face n := fun x => (h.val x:ℝ)

theorem Zed.sub {x y : ℝ} (hx : Zed x) (hy : Zed y) : Zed (x-y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,Int.cast_sub ..⟩

theorem Zed.chain {x y z : ℝ} (h : Zed (x-y)) (k : Zed (y-z)) : Zed (x-z) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i+j,by rw [Int.cast_add,hi,hj]; ring⟩

theorem Whole.neg {J : Flow n} (h : Whole J) : Whole (-J) := by
  intro a x
  obtain ⟨i,hi⟩ := h a x
  exact ⟨-i,by rw [Int.cast_neg,hi]; rfl⟩

theorem Whole.sub {J K : Flow n} (h : Whole J) (k : Whole K) : Whole (J-K) :=
  fun a x => (h a x).sub (k a x)

theorem whole_real (j : Current n) : Whole (realJ j) := fun _ _ => ⟨_,rfl⟩

theorem discrete_height {f : Face n} (h : Whole (rot f)) (x : Site n) (a : Bool) :
    Zed (f (x+step a)-f x) := by
  cases a
  · have hh := h.neg true (x+step false)
    simpa [rot,back_at] using hh
  have hh := h false (x+step true)
  simpa [rot,back_at] using hh

theorem discrete_axis {f : Face n} (h : Whole (rot f)) (x : Site n) (a : Bool) (k : ℕ) :
    Zed (f (x+k • step a)-f x) := by
  induction k with
  | zero => simp [Zed]
  | succ k ih =>
    rw [add_smul,one_smul,← add_assoc]
    exact (discrete_height h _ _).chain ih

theorem discrete_root {f : Face n} (h : Whole (rot f)) (x : Site n) : Zed (f x-f 0) := by
  have hh := (discrete_axis h (0+x.1.val • step false) true x.2.val).chain
    (discrete_axis h 0 false x.1.val)
  rw [zero_add,← coord_path x] at hh
  exact hh

theorem rot_uniform (n : ℕ) (b : ℝ) : rot (b • (1:Face n)) = 0 := by
  funext a x
  cases a <;> simp [rot,back_at]

theorem recover_height {f : Face n} (h : Whole (rot f)) :
    ∃ k : Pinned n, rot (castH k) = rot f := by
  choose a ha using discrete_root h
  have hz : a 0 = 0 := by exact_mod_cast (ha 0).trans (sub_self _)
  let k : Pinned n := ⟨a,hz⟩
  have he : castH k = f - f 0 • (1:Face n) := by
    funext x
    rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]; exact ha x
  exact ⟨k,by rw [he,rot_sub,rot_uniform,sub_zero]⟩

end Height
end Plaquette
