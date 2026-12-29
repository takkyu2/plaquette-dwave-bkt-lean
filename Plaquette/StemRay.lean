module

public import Plaquette.StemLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A change of orientation acts on the traversal independently of the sign of the charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Seed.Pool
variable {π : Coarse.Picture n} (T₀ : Track.Primal π)

theorem next_eq (b : Bool) :
    f = next b e ↔ f.2 = e.2 ∧ (if b then tip f = e.1 else f.1 = tip e) := by
  cases b
  · simp only [next,Bool.false_eq_true,ite_false,Prod.ext_iff]
    exact and_comm
  rw [Prod.ext_iff]
  simp only [next,ite_true,tip]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨r,by rw [r,h,sub_add_cancel]⟩
  rintro ⟨r,h⟩
  rw [r] at h
  exact ⟨eq_sub_of_add_eq h,r⟩

theorem next_dir (b : Bool) (e : Bond n) : (next b e).2 = e.2 :=
  ((next_eq b).mp rfl).1

theorem same_rev (h : e.2 = f.2) : T₀.rev e = T₀.rev f := by
  have he := T₀.sign e
  rw [h,T₀.sign] at he
  cases hb : T₀.time <;> simp [hb] at he <;> exact he.symm

theorem next_pass (b : Bool) (e : Bond n) :
    onBond π (next b e) = next (T₀.rev e ^^ b) (onBond π e) := by
  rw [next_eq]
  refine ⟨congrArg π.dir (next_dir b e),?_⟩
  have he := ((next_eq (f:=next b e) (e:=e) b).mp rfl).2
  have hx := same_rev T₀ (next_dir b e)
  cases b
  · have hv := congrArg T₀.move (show (next false e).1 = tip e from he)
    rw [T₀.depart,T₀.toTip,hx] at hv
    cases h : T₀.rev e <;> simp [h] at hv ⊢ <;> exact hv
  have hv := congrArg T₀.move (show tip (next true e) = e.1 from he)
  rw [T₀.toTip,T₀.depart,hx] at hv
  cases h : T₀.rev e <;> simp [h] at hv ⊢ <;> exact hv

def spin : Mark n ↪ Mark n :=
  change (onBond π).toEmbedding T₀.rev (fun e => direction π e.2)

theorem spin_ray (p : Mark n) (i : ℕ) :
    ray (spin T₀ p) i = onBond π (ray p i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ray,ray,ih,next_pass T₀,same_rev T₀ (ray_dir _ _)]
    rfl

end Stem
end Plaquette
