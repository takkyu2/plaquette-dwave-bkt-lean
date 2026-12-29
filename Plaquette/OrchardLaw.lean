module

public import Plaquette.OrchardCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A contraction inequality for local changes of the insertion weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


variable (hu : live G u D) (hv : live G v D)

omit [DecidableEq α] in
theorem near (h : live G u D) (hx : x ∈ D) :
    fee (pay u) (hood G D x) ≤ 2 := Sparse.near h hx

include hu hv

theorem increase (ha : A ⊆ D) (hx : x ∈ D) (hd : ‖u x-v x‖ ≤ δ)
    (e : α → ℝ) (h : ∀ y ∈ hood G D x, ∀ Z ⊆ D, ‖ins G u Z y - ins G v Z y‖ ≤ e y) :
    ‖ins G u A x-ins G v A x‖ ≤ 2*δ + ‖u x‖ * (4*∑ y ∈ hood G D x, e y) := by
  have hs : hood G D x ⊆ D := filter_subset ..
  have hh := (erase_subset x A).trans ha
  have ht := compare hu hv hh hs h
  have hf := hv.bound hh hs
  have hn : 0 ≤ ∑ y ∈ hood G D x, e y :=
    sum_nonneg fun y hy => (norm_nonneg _).trans (h y hy A ha)
  have hm : fee (pay u) (hood G D x) * fee (pay v) (hood G D x) ≤ 4 :=
    (mul_le_mul (near hu hx) (near hv hx) (fee_pos ..).le (by norm_num)).trans_eq (by norm_num)
  by_cases h₀ : x ∈ A
  · rw [hu.rate ha h₀,hv.rate ha h₀,add_sub_add_left_eq_sub]
    let a := quotGas G u (hood G D x) (A.erase x)
    let b := quotGas G v (hood G D x) (A.erase x)
    rw [show u x*a-v x*b = (u x-v x)*b + u x*(a-b) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,mul_comm 2]
    exact add_le_add (mul_le_mul hd (hf.trans (near hv hx)) (norm_nonneg _)
      ((norm_nonneg _).trans hd)) (mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_right hm hn)) (norm_nonneg _))
  have hδ := (norm_nonneg _).trans hd
  rw [ins,ins,erase_eq_of_notMem h₀,div_self (hu.valid ha),div_self (hv.valid ha),sub_self,norm_zero]
  positivity

theorem no_layers (ha : A ⊆ D) (hd : ‖u x-v x‖ ≤ δ) :
    ‖ins G u A x-ins G v A x‖ ≤ 2*δ + ‖u x‖*4 := by
  by_cases h₀ : x ∈ A
  · have hv' : ‖v x‖ ≤ δ + ‖u x‖ := by
      have he := norm_sub_norm_le (v x) (u x)
      rw [norm_sub_rev] at he
      linarith only [hd,he]
    rw [← sub_add_sub_cancel (ins G u A x) 1 (ins G v A x)]
    refine (norm_add_le ..).trans ?_
    rw [norm_sub_rev 1]
    have hu' := Sparse.insert_norm hu (w:=u) (fun _ _ => le_rfl) ha h₀
    have hv'' := Sparse.insert_norm hv (w:=v) (fun _ _ => le_rfl) ha h₀
    unfold ins
    unfold pay at hu' hv''
    linarith only [hu',hv'',hv']
  have hδ := (norm_nonneg _).trans hd
  rw [ins,ins,erase_eq_of_notMem h₀,div_self (hu.valid ha),div_self (hv.valid ha),sub_self,norm_zero]
  positivity

end Orchard
end Polymer
end Plaquette
