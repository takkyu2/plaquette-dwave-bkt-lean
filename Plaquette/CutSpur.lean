module

public import Plaquette.CutLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Orthogonal signals from one transmitted species sum and all time eigenprofiles. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


variable {C : Type} [Fintype C] [DecidableEq C]

def ray (l : Levels) (δ r : ℝ) (u : Fin N) (j : Fin m) (c : C) : Signal C (Tick N m) :=
  fun z => mark u (vec l δ j) z • spur r c

theorem ray_dot (l : Levels) (δ r : ℝ) (u v : Fin N) (j k : Fin m) (c h : C) :
    Surface.metric (circle N m) (ray l δ r u j c) (ray l δ r v k h) =
      if u = v ∧ j = k ∧ c = h then r^2 else 0 := by
  have he (z : Tick N m) :
      ray l δ r u j c z ⬝ᵥ ray l δ r v k h z =
        mark u (vec l δ j) z * mark v (vec l δ k) z * (spur r c ⬝ᵥ spur r h) := by
    rw [ray,ray,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  simp only [Surface.metric,he]
  have hm := mark_product u v (vec l δ j) (vec l δ k)
  rw [circle_sum,vec_dot] at hm
  rw [circle_sum]
  simp only [← Finset.sum_mul,← add_mul,hm,spur_dot]
  by_cases hu : u = v <;> by_cases hj : j = k <;> by_cases hc : c = h <;> simp [hu,hj,hc]

omit [Fintype κ] [DecidableEq κ] in
theorem ray_insert (l : Levels) (δ r : ℝ) (u : Fin N) (j : Fin m) (c : C) (z : Tick N m)
    (F : C → Sq κ) :
    ∑ i, ray l δ r u j c z i • F i = mark u (vec l δ j) z • r • F c := by
  simp only [ray,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,spur_insert]

theorem duet_inj : ∀ i j b c, duet i b = duet j c ↔ i = j ∧ b = c := by decide

variable (a : Fin n)

def entrance (i : Label (Face a d) N m) (u : Bool) : Gate a d :=
  (i.1,.inl (duet i.2.2.2.1 u),false,i.2.2.1)

theorem entrance_eq (i j : Label (Face a d) N m) (b c : Bool) :
    (i.2.1 = j.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 ∧ entrance a i b = entrance a j c) ↔
      i = j ∧ b = c := by
  rcases i with ⟨x,u,q,k,t⟩
  rcases j with ⟨y,v,p,h,z⟩
  simp only [entrance,Prod.mk.injEq,Sum.inl.injEq,duet_inj]
  tauto

theorem rays (l : Levels) (δ r : ℝ) (N m d : ℕ) :
    Signals (circle N m) (fun (i : Label (Face a d) N m) b =>
      ray l δ r i.2.1 i.2.2.2.2 (entrance a i b)) (r^2) := by
  refine ⟨sq_nonneg _,?_⟩
  intro i j b c
  rw [ray_dot]
  exact if_congr (entrance_eq a i j b c) rfl rfl

end Fold


end Dimer
end Mol
end Plaquette
