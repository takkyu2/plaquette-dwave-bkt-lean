module

public import Plaquette.OrchardDecay
public import Plaquette.LoamCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compare the cost of deleting a fixed set in two gases by local information only. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


open Coarse.Loam

variable {N : ℕ}

omit [DecidableEq α] in
theorem fee_le (hu : live G u D) (hb : B ⊆ D) (hc : B.card ≤ N) :
    fee (pay u) B ≤ Real.exp (N:ℝ) := by
  have h := sum_le_sum (s:=B) (fun _ hx => Sparse.point hu (hb hx))
  rw [sum_const,nsmul_eq_mul] at h
  apply Real.exp_le_exp.mpr
  linarith only [show (B.card:ℝ) ≤ N by exact_mod_cast hc,h,Nat.cast_nonneg (α:=ℝ) B.card]

theorem money (hu : live G u D) (ha : A ⊆ D) (hb : B ⊆ A) :
    ‖up G u B A‖ ≤ fee (pay u) B := by
  obtain ⟨z,hz,ht⟩ := Sparse.remove_log hu (w:=u) (fun _ _ => le_rfl) ha hb
  rw [up,hz,mul_div_cancel_right₀ _ (hu.valid (sdiff_subset.trans ha)),Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ht))

def total (N : ℕ) := Real.exp (N:ℝ) + Real.exp (N:ℝ)^4*(N:ℝ)
def bill (K : ℕ) (δ : ℝ) (m : ℕ) := 2*δ + residual K δ m

theorem dual_up (hu : live G u D) (hv : live G v D) (hδ : 0 ≤ δ)
    (ha : A ⊆ D) (hb : B ⊆ A) (hc : B.card ≤ N) (h : ∀ x ∈ B, agree G D K δ u v m x) :
    Dual (bill K δ m) (up G u B A) (up G v B A) (total N) := by
  have ht := hb.trans ha
  have h₁ := fee_le hu ht hc
  have h₂ := fee_le hv ht hc
  have h₃ := (money hu ha hb).trans h₁
  have h₄ := (money hv ha hb).trans h₂
  have h₅ : Real.exp (N:ℝ) ≤ total N := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ bill K δ m := by unfold bill residual; positivity
  refine ⟨h₃.trans h₅,h₄.trans h₅,?_⟩
  have hl := compare hu hv ha ht (e:=fun _ => bill K δ m)
    (fun x hx _ he => short hu hv hδ (ht hx) (h x hx) he)
  rw [sum_const,nsmul_eq_mul] at hl
  have hf : ‖quotGas G u B A-quotGas G v B A‖ ≤
      Real.exp (N:ℝ)*Real.exp N * ((N:ℝ)*bill K δ m) :=
    hl.trans (mul_le_mul (mul_le_mul h₁ h₂ (fee_pos ..).le (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp) (by positivity) (by positivity))
  have hq : up G u B A - up G v B A =
      up G u B A * (quotGas G v B A-quotGas G u B A) * up G v B A := by
    have hv₁ := hv.valid ha
    have hu₁ := hu.valid ha
    have hv₂ := hv.valid (A:=A \ B) (sdiff_subset.trans ha)
    have hu₂ := hu.valid (A:=A \ B) (sdiff_subset.trans ha)
    unfold up quotGas
    field_simp
  rw [hq,norm_mul,norm_mul,norm_sub_rev]
  refine (mul_le_mul (mul_le_mul h₃ hf (norm_nonneg _) (by positivity)) h₄ (norm_nonneg _)
    (by positivity)).trans ?_
  rw [total,mul_add]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact le_of_eq (by ring)

end Orchard
end Polymer
end Plaquette
