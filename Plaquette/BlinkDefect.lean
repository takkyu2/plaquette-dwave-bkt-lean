module

public import Plaquette.BlinkSlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! A volume-independent insertion estimate by discrete iteration and the exponential limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

namespace Blink
open Time Filter Topology Surface
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {H : Sq κ} {F : Fin 4 → Sq κ} {δ a r : ℝ}

def price (a r : ℝ) (n : ℕ) := n*r*4*a*Real.exp (n*(8*r))

theorem growth {s : Fock (Fin 4)} (ha : 0 ≤ a) (hr : 0 ≤ r) (n : ℕ) :
    price a r n + |r| * ∑ _i ∈ s, (a*Real.exp (n*(8*r)) + 2*price a r n) ≤
      price a r (n+1) := by
  rw [abs_of_nonneg hr,sum_const,nsmul_eq_mul]
  have hs : (s.card:ℝ) ≤ 4 := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin _)
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (show
    0 ≤ a*Real.exp (n*(8*r)) + 2*price a r n by unfold price; positivity)) hr
  unfold price at *
  rw [Nat.cast_succ,add_mul _ _ (8*r),one_mul,Real.exp_add]
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8*r))
    (show 0 ≤ ((n:ℝ)*r+1*r)*4*a*Real.exp (n*(8*r)) by positivity)
  linarith only [he,hb,show 0 ≤ r^2*a*Real.exp (n*(8*r)) by positivity]

theorem bound (he : ∀ i, Slip H (F i) δ a) (hf : ∀ i, BoundedTag (F i))
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (n : ℕ) (hu : n*(r*δ) ≤ δ)
    (s : Fock (Fin 4)) :
    Estimate H (n*(r*δ)) (price a r n) (defect H F δ r n s) := by
  induction n generalizing s with
  | zero =>
    simp only [defect,scan_start,price,Nat.cast_zero,zero_mul,heat_zero,one_mul,sub_self]
    exact Estimate.zero H _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_*(r*δ))] at hu ⊢
    rw [difference]
    have hh := mul_nonneg hr hδ
    have ht (u : Fock (Fin 4)) := (Estimate.free H hh).times (ih (by linarith only [hu,hh]) u)
    simp only [one_mul] at ht
    have hm (i : Fin 4) := scan_control H (le_refl (0:ℝ)) hr F hf n (s.erase i)
    simp only [mul_zero] at hm
    have hx (i : Fin 4) := (((he i _ (by positivity) hu).times (hm i)))
    simp only [add_zero] at hx
    have hy (i : Fin 4) := (Estimate.insert H (hf i)).times (ht (s.erase i))
    simp only [zero_add] at hy
    have hz (i : Fin 4) := ((hx i).plus (hy i)).smul (signAt Fin.val i s)
    simp only [sign_abs,one_mul] at hz
    exact ((ht s).plus ((Estimate.many (d:=s) (fun i _ => hz i)).smul r)).mono (growth ha hr n)

theorem concentrate (he : ∀ i, Slip H (F i) δ a) (hf : ∀ i, BoundedTag (F i))
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (s : Fock (Fin 4)) :
    Estimate H δ (4*a*Real.exp 8)
      (heat H δ * Surface.block 0 Fin.val F s - Surface.block ((-δ) • H) Fin.val F s) := by
  have hz := scan_limit H Fin.val F 0 s
  rw [neg_zero,zero_smul] at hz
  refine Estimate.closed (c:=fun _ => 4*a*Real.exp 8) ?_ tendsto_const_nhds
    ((hz.const_mul (heat H δ)).sub (scan_limit H Fin.val F δ s))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hr : 0 ≤ dt n := by unfold dt; positivity
  have hn' : (n:ℝ)*dt n = 1 := mul_inv_cancel₀ (by positivity)
  have hb := bound he hf ha hδ hr n (by rw [← mul_assoc,hn',one_mul]) s
  simpa only [price,defect,← mul_assoc,mul_comm (8:ℝ) (dt n),mul_right_comm (n:ℝ) (8:ℝ),
    hn',one_mul] using hb

end Blink

end Optic
end Mol
end Plaquette
