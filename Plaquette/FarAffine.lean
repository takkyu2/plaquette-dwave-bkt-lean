module

public import Plaquette.FarMean
public import Plaquette.FarPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Perturbation at one point of a finite affine average near the infimum of its quadratic energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {X J : Type} [Fintype J] {K : X → X → ℝ} {p : ℝ}

def energies (K : X → X → ℝ) : Set ℝ :=
  {r | ∃ J : Type, ∃ _inst : Fintype J, ∃ x : J → X, ∃ w : J → ℝ,
    (∑ i, w i) = 1 ∧ energy K x w = r}

def Good (K : X → X → ℝ) (p : ℝ) :=
  (∀ x y, K x y = K y x) ∧ (∀ x, K x x = 1) ∧ p ∈ lowerBounds (energies K)

def mixAt (K : X → X → ℝ) (x : J → X) (w : J → ℝ) (y : X) :=
  ∑ i, w i * K (x i) y

theorem one_energy (hd : ∀ x, K x x = 1) (y : X) : 1 ∈ energies K := by
  refine ⟨Unit,inferInstance,fun _ => y,fun _ => 1,by simp,?_⟩
  simp [energy,formOf,hd]

theorem perturb (h : Good K p) (x : J → X) {w : J → ℝ} (hw : ∑ i, w i = 1)
    (y : X) (t : ℝ) :
    (1-t)^2 * energy K x w + 2*(1-t)*t*mixAt K x w y + t^2 ∈ energies K := by
  let z : Option J → X := fun i => i.elim y x
  let u : Option J → ℝ := fun i => i.elim t (fun j => (1-t)*w j)
  refine ⟨Option J,inferInstance,z,u,?_,?_⟩
  · rw [Fintype.sum_option]
    change t + ∑ j, (1-t)*w j = 1
    rw [← Finset.mul_sum,hw]; ring
  rw [energy,formOf,Fintype.sum_option]
  simp only [Fintype.sum_option,z,u,Option.elim_none,Option.elim_some,h.2.1,sum_add_distrib]
  have hh : ∑ i, t*((1-t)*w i)*K y (x i) = (1-t)*t*mixAt K x w y := by
    rw [mixAt,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h.1 y]; ring
  have ht : ∑ i, ((1-t)*w i)*t*K (x i) y = (1-t)*t*mixAt K x w y := by
    rw [mixAt,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hs : ∑ i, ∑ j, ((1-t)*w i)*((1-t)*w j)*K (x i) (x j) = (1-t)^2*energy K x w := by
    simp only [energy,formOf,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hh,ht,hs]
  ring

theorem tight {t e z : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) (he : 0 ≤ e) (hc : e < p + t^2)
    (ha : ∀ r : ℝ, p ≤ (1-r)^2*e + 2*(1-r)*r*z + r^2) : |z-e| ≤ 2*t := by
  have hm := mul_nonneg (sq_nonneg t) he
  have hs := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-t)*t from mul_pos (mul_pos (by norm_num) (by linarith)) ht)
    linarith only [ha t,hc,hm,hs,sq_nonneg t]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+t)*t by positivity)
  linarith only [ha (-t),hc,hm,pow_nonneg ht.le 3,sq_nonneg t]

end Far
end Crystal
end Plaquette
