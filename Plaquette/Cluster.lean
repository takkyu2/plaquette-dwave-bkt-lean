module

public import Plaquette.RotationRange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Extensive sums of generators with a bounded number of incident interactions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {E : Type} [Fintype E] [DecidableEq E]
  {Z : E → Sq κ} {U : Finset E} {A : Sq κ} {g J M : ℝ} {d : ℕ}

inductive Ext (Z : E → Sq κ) (k : ℕ) : Sq κ → ℝ → Prop
  | single {A : Sq κ} {U : Finset E} {M : ℝ} (a : Enabled Z U A) (b : U.card ≤ k) (c : ‖A‖ ≤ M) :
    Ext Z k A M
  | join {A B : Sq κ} {M N : ℝ} (a : Ext Z k A M) (b : Ext Z k B N) :
    Ext Z k (A+B) (M+N)
  | relax {A : Sq κ} {M N : ℝ} (a : Ext Z k A M) (b : M ≤ N) :
    Ext Z k A N

variable {k : ℕ}

omit [Fintype E] [DecidableEq E] in
theorem Ext.sum {α : Type} (s : Finset α) (f : α → Sq κ) (w : α → ℝ)
    (h : ∀ i ∈ s, Ext Z k (f i) (w i)) :
    Ext Z k (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact .single (U:=∅) (fun _ _ => Commute.zero_right _) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .join (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype E] [DecidableEq E] in
theorem Ext.bound (h : Ext Z k A M) : ‖A‖ ≤ M := by
  induction h with
  | single _ _ hc => exact hc
  | join _ _ ih ik => exact plus_cap ih ik
  | relax _ he ih => exact ih.trans he

theorem Ext.next (h : Ext Z k A M) (hz : Radius Z d J) :
    Ext Z (k+d) (lie (∑ i, Z i) A) (2*J*k*M) := by
  have hj := hz.1
  induction h with
  | @single A U a ha hb hc =>
    rw [ha.sum]
    apply Ext.relax (M:=∑ _ ∈ U, 2*J*a)
    · refine Ext.sum U (fun i => lie (Z i) A) (fun _ => 2*J*a) ?_
      intro i _
      obtain ⟨V,hv,he⟩ := hz.2.2 i
      apply Ext.single (ha.ad he) ((card_union_le ..).trans (Nat.add_le_add hb hv))
      exact (lie_norm _ _).trans (mul_le_mul (by gcongr; exact hz.2.1 i) hc
        (norm_nonneg _) (by positivity))
    rw [sum_const,nsmul_eq_mul,show 2*J*k*a = (k:ℝ)*(2*J*a) by ring]
    have : 0 ≤ a := (norm_nonneg _).trans hc
    gcongr
  | join _ _ ih ik =>
    rw [lie_add,mul_add]
    exact .join ih ik
  | relax _ he ih => exact .relax ih (mul_le_mul_of_nonneg_left he (by positivity))

theorem Ext.evolve (h : Ext Z k A M) (hz : Radius Z d J)
    (hp : 0 ≤ g) (hg : 12*J*(d:ℝ)*g ≤ 1) :
    ‖rot (∑ i, Z i) g A‖ ≤ Real.exp (12 * J * (k:ℝ) * g) * M := by
  have hj := hz.1
  induction h with
  | single ha hb hc =>
    exact (short_range hz hg hp ha).trans
      (mul_le_mul (Real.exp_le_exp.mpr (by gcongr)) hc (norm_nonneg _) (Real.exp_pos _).le)
  | join _ _ ih ik =>
    rw [rot_add,mul_add]
    exact plus_cap ih ik
  | relax _ he ih => exact ih.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

theorem Ext.uniform (h : Ext Z k A M) (hz : Radius Z d J)
    (hk : k ≤ 4*d) (hg : 48*J*(d:ℝ)*g ≤ 1) :
    ∀ t ∈ Set.Icc 0 g, ‖rot (∑ i, Z i) t A‖ ≤ 3*M := by
  intro t ht
  have hp := ht.1
  have hj := hz.1
  have hu : 12*J*(d:ℝ)*t ≤ 1 := by
    have hw := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 48*J*(d:ℝ) by positivity)
    linarith
  refine (h.evolve hz hp hu).trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans h.bound))
  apply le_trans _ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
  apply Real.exp_le_exp.mpr
  have h₁ : (k:ℝ) ≤ 4*d := by exact_mod_cast hk
  calc
    _ ≤ 12*J*(4*d)*g := by gcongr; exact ht.2
    _ ≤ _ := by linarith

end Beads
end Plaquette
