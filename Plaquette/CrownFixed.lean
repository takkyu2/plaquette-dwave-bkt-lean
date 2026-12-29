module

public import Plaquette.CrownRelabel
public import Plaquette.CrownPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Permutation invariance and exchange of any two unused labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

def Fixed (D : Finset (Tag J)) (X : Double J) :=
  ∀ e : Shuffle J, (∀ i ∈ D, actTag e i = i) → relabel e X = X

theorem group_average (J : Type) [Fintype J] [DecidableEq J] (c : Bool) (A : Sq Bool) :
    group J c A = (pop J)⁻¹ • ∑ i, tag (c,i) A := by
  rw [group,mean,total,map_smul,map_sum]
  rfl

theorem relabel_group (e : Shuffle J) (c : Bool) (A : Sq Bool) :
    relabel e (group J c A) = group J c A := by
  rw [group_average,map_smul,map_sum]
  exact congrArg _ (Fintype.sum_equiv (e c) _ _ fun i => relabel_tag e (c,i) A)

theorem relabel_engine (e : Shuffle J) (t q γ : ℝ) :
    relabel e (engine J t q γ) = engine J t q γ := by
  simp only [engine,cross,map_smul,map_add,map_sub,map_mul,map_one,relabel_tr,relabel_group]

variable {D E : Finset (Tag J)}
theorem Fixed.weaken (h : Fixed D X) (he : D ⊆ E) : Fixed E X :=
  fun e k => h e fun i hi => k i (he hi)

theorem Fixed.mul (hx : Fixed D X) (hy : Fixed D Y) : Fixed D (X*Y) :=
  fun e he => by rw [map_mul,hx e he,hy e he]

theorem Fixed.one (D : Finset (Tag J)) : Fixed D 1 := fun e _ => map_one (relabel e)

open scoped Matrix.Norms.Operator in
theorem Fixed.wait (D : Finset (Tag J)) (t q γ s : ℝ) :
    Fixed D (waitFor (engine J t q γ) s) := by
  intro e _
  have hc : Continuous (relabel e) := (relabel e).toLinearMap.continuous_of_finiteDimensional
  have hh := map_exp (relabel e) hc (s • engine J t q γ)
  rw [map_smul,relabel_engine] at hh
  exact hh

theorem Fixed.grouped (D : Finset (Tag J)) (c : Bool) (A : Sq Bool) :
    Fixed D (group J c A) := fun e _ => relabel_group e c A

theorem Fixed.tagged {i : Tag J} (hi : i ∈ D) (A : Sq Bool) : Fixed D (tag i A) :=
  fun e he => by rw [relabel_tag,he i hi]


theorem swap_available (c : Bool) (hi : (c,i) ∉ D) (hj : (c,j) ∉ D)
    (hx : Fixed D X) (hy : Fixed D Y) (A : Sq Bool) :
    (X * tag (c,i) A * Y).trace = (X * tag (c,j) A * Y).trace := by
  let e : Shuffle J := fun b => if b=c then Equiv.swap i j else Equiv.refl _
  have he : ∀ v ∈ D, actTag e v = v := by
    rintro ⟨b,x⟩ hx
    by_cases hb : b=c
    · subst b
      have hu : x ≠ i := by intro h;exact hi (h ▸ hx)
      have hv : x ≠ j := by intro h;exact hj (h ▸ hx)
      simp [actTag,e,Equiv.swap_apply_of_ne_of_ne hu hv]
    simp [actTag,e,hb]
  have ha : actTag e (c,i) = (c,j) := by simp [actTag,e]
  rw [← relabel_trace e,map_mul,map_mul,hx e he,hy e he,relabel_tag,ha]

end Crown
end Plaquette
