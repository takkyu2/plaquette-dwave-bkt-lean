module

public import Plaquette.CedarFold
public import Plaquette.WallCharge
import Mathlib.Tactic.Linarith

/-! The diagonal occupation amplitude fixes the electronic charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

open Surface.Phase
variable {H : Op I} {x : Fock I → ℝ} {e : ℝ}

def Half (H : Op I) :=
  ∃ (e : ℝ) (x : Fock I → ℝ), Cedar.Line H x e ∧
    ∀ s, x s ≠ 0 → 2*s.card = Fintype.card I

theorem symmetry (h : Cedar.Line H x e) {B : Op I} (hb : Commute H B) :
    ∃ z : ℝ, B *ᵥ x = z • x := by
  apply h.2.2.2.1
  rw [mulVec_mulVec,hb.eq,← mulVec_mulVec,h.2.1,mulVec_smul]

theorem on_sector (h : Cedar.Line H x e) {v : Fock I → ℝ} (hv : Shift v H 0)
    {s t : Fock I} (hs : x s ≠ 0) (ht : x t ≠ 0) : v s = v t := by
  have hb : Commute H (diagonal v) := by
    change H * diagonal v = diagonal v * H
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases he : H i j = 0
    · simp [he]
    rw [sub_eq_zero.mp (hv i j he),mul_comm]
  obtain ⟨z,hz⟩ := symmetry h hb
  have he (a : Fock I) (ha : x a ≠ 0) : v a = z := by
    have hk := congrFun hz a
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hk
    exact mul_right_cancel₀ ha hk
  exact (he _ hs).trans (he _ ht).symm

variable {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]

omit [DecidableEq I] in
theorem port_card (f : K ⊕ K ≃ I) (p : Signs K) :
    2*((port f p).perm (∅,∅)).card = Fintype.card I := by
  change 2*(f.finsetCongr ((∅ : Finset K).disjSum (∅ : Finset K)ᶜ)).card = _
  rw [← Fintype.card_congr f]
  simp [Equiv.finsetCongr_apply,Fintype.card_sum,two_mul]

theorem ground (f : K ⊕ K ≃ I) (p : Signs K)
    {A : Op K} {T : J → Op K} {r : J → ℝ} {a : ℝ}
    (hp : (port f p).push (Cedar.lift A T r) = -(H + a • 1))
    (h : H.IsSymm) (hq : Shift (numberHalf I) H 0)
    (hr : ∀ i, 0 < r i) (hg : Cedar.Generates A T) : Half H := by
  obtain ⟨x,hx,hn⟩ := Cedar.reflected hp h hr hg
  refine ⟨_,x,hx,fun t ht => ?_⟩
  have he := on_sector hx hq ht (hn ∅)
  simp only [numberHalf,charge,sum_const,nsmul_eq_mul] at he
  have ht' := mul_right_cancel₀ (by norm_num : (1/2 : ℝ) ≠ 0) he
  rw [show t.card = ((port f p).perm (∅,∅)).card by exact_mod_cast ht']
  exact port_card f p

end Plum
end Plaquette
