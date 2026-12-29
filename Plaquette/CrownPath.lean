module

public import Plaquette.CrownRate
public import Plaquette.HeatWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Contractions interspersed with imaginary-time evolutions. A word can be cut at any time. -/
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

variable {K U V B T : Sq κ} {s z : ℝ}

def waitFor (K : Sq κ) (s : ℝ) := exp (s • K)

theorem wait_add (K : Sq κ) (s t : ℝ) :
    waitFor K (s+t) = waitFor K s * waitFor K t := by
  rw [waitFor,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _)

@[simp] theorem wait_zero (K : Sq κ) : waitFor K 0 = 1 := by simp [waitFor]
@[simp] theorem wait_one (K : Sq κ) : waitFor K 1 = exp K := by simp [waitFor]
theorem wait_tr (h : K.IsSymm) (s : ℝ) : (waitFor K s)ᵀ = waitFor K s := by
  rw [waitFor,← Matrix.exp_transpose,transpose_smul,h.eq]

inductive Path (K : Sq κ) : ℝ → Sq κ → Prop
  | free {s : ℝ} (hs : 0 ≤ s) : Path K s (waitFor K s)
  | mark {U : Sq κ} (hu : ‖U‖ ≤ 1) : Path K 0 U
  | cat {s t : ℝ} {U V : Sq κ} (hu : Path K s U) (hv : Path K t V) :
      Path K (s+t) (U*V)

namespace Path
theorem cast (h : Path K s U) (e : s=t) : Path K t U := e ▸ h

theorem nn (h : Path K s U) : 0 ≤ s := by
  induction h with
  | mark => exact le_rfl
  | free hs => exact hs
  | cat _ _ ih ik => exact add_nonneg ih ik

theorem tr (h : K.IsSymm) (hu : Path K s U) : Path K s Uᵀ := by
  induction hu with
  | mark hu => exact .mark (by rw [norm_tr];exact hu)
  | free hs => rw [wait_tr h];exact .free hs
  | cat _ _ ih ik => rw [transpose_mul,add_comm];exact .cat ik ih

theorem cut (h : Path K s U) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=s) :
    ∃ X Y, Path K a X ∧ Path K b Y ∧ U = X*Y := by
  induction h generalizing a b with
  | mark hu =>
    rw [show a=0 by linarith,show b=0 by linarith]
    exact ⟨_,_,.mark hu,.free le_rfl,by simp⟩
  | free hs =>
    exact ⟨_,_,.free ha,.free hb,by rw [← he,wait_add]⟩
  | @cat s t X Y hx hy ih ik =>
    rcases le_total a s with h|h
    · obtain ⟨P,Q,hp,hq,rfl⟩ := ih ha (sub_nonneg.mpr h) (by ring)
      exact ⟨_,_,hp,(hq.cat hy).cast (by linarith),Matrix.mul_assoc ..⟩
    obtain ⟨P,Q,hp,hq,rfl⟩ := ik (sub_nonneg.mpr h) hb (by linarith)
    exact ⟨_,_,(hx.cat hp).cast (by linarith),hq,(Matrix.mul_assoc ..).symm⟩

theorem zero_size [Nonempty κ] (h : Path K s U) (hs : s=0) : ‖U‖ ≤ 1 := by
  induction h with
  | mark hu => exact hu
  | free => rw [hs,wait_zero];simp
  | cat hx hy ih ik =>
    have hh := hx.nn
    have hk := hy.nn
    exact (product_le (ih (by linarith)) (ik (by linarith))).trans (by norm_num)

variable [Nonempty κ]
theorem segment (h : Path K s U) : Time.Segment (-K) s U := by
  induction h with
  | mark hu => exact .mark _ hu
  | free hs => simpa only [Time.heat,smul_neg,neg_smul,neg_neg,waitFor] using
      Time.Segment.free (-K) hs
  | cat _ _ ih ik => exact ih.concat ik

theorem bound (h : K.IsSymm) (hu : Path K s U) (he : s=1) :
    |U.trace| ≤ (exp K).trace := by
  subst s
  simpa only [Time.partition,Time.heat,smul_neg,neg_smul,neg_neg,one_smul] using
    hu.segment.bound h.neg

end Path

end Crown
end Plaquette
