module

public import Plaquette.BellGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Bound the excess energy by a Bell overlap, a small constant and a site field. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {L R F : Rep κ}


theorem bUnit_form (h : Apart L R) (a b : Bool) (x : κ → ℝ) :
    x ⬝ᵥ (bUnit L R a b *ᵥ x) =
    ∑ k, readPair L R x k (a,a) * readPair L R x k (b,b) :=
  axes_form h x _ _ (false,false)

theorem bell_form (h : Apart L R) (x : κ → ℝ) :
    x ⬝ᵥ (bell L R *ᵥ x) =
      ∑ k, (readPair L R x k (false,false) - readPair L R x k (true,true))^2 := by
  simp only [bell,sub_mulVec,add_mulVec,dotProduct_add,dotProduct_sub,bUnit_form h,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem field_pair (L R : Rep κ) :
    L.z * R.P + L.P * R.z = bUnit L R true true - bUnit L R false false := by
  simp only [Rep.z,rz,Rep.P,both_atoms,bUnit,axes,map_smul,map_sub,map_add,Matrix.smul_mul,
    Matrix.mul_smul,mul_add,add_mul,mul_sub,sub_mul]
  module

theorem field_form (h : Apart L R) (x : κ → ℝ) :
    x ⬝ᵥ ((L.z * R.P + L.P * R.z) *ᵥ x) =
      ∑ k, ((readPair L R x k (true,true))^2 - (readPair L R x k (false,false))^2) := by
  rw [field_pair,sub_mulVec,dotProduct_sub,bUnit_form h,bUnit_form h,sum_sub_distrib]
  simp only [sq]

theorem joint_price {p q : Bool} (h : Apart L R) (hne : p ≠ q)
    {μ : Sq κ →ₗ[ℝ] ℝ} (hk : Law μ) :
    μ (reward L R p q) ≤ 31.5 + prize * μ (bell L R) -
      pole * (μ (L.z * R.P) + μ (L.P * R.z)) := by
  have hp : μ (reward L R p q) ≤ μ ((31.5:ℝ) • bed L R + prize • bell L R -
      pole • (L.z * R.P + L.P * R.z)) := by
    apply hk.mono
    intro x
    rw [reward,pair_form h,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
      dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      bed_form h,bell_form h,field_form h]
    simp only [smul_eq_mul,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => upper_prize hne _
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at hp
  linarith only [hp,(hk.proj_le (bed_proj h)).1]

theorem prize_le : prize ≤ 41.25 := by unfold prize; linarith only [summit_range.2]

namespace Net
variable {I E : Type} [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)
include h

theorem outer_link {g : ℝ} (hc : G.Cold μ (200000*g)) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (e : E) (he : G.p e ≠ G.q e) :
    μ (G.W e) - G.trialGain e ≤ 15.76 + prize * (μ (bell (G.l e) (G.r e)) - 1) -
    pole * (μ (G.up (G.left e)) + μ (G.up (G.right e))) := by
  have h₁ := G.field_error h hc hg hi (G.left e) (G.right e)
  have h₂ := G.field_error h hc hg hi (G.right e) (G.left e)
  rw [← h.tr (G.up _ * _),transpose_mul,up,Rep.z_tr,(G.l e).P_proj.symm.eq] at h₂
  have h₃ := (abs_mul pole _).trans_le (mul_le_mul pole_cap
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _) (by norm_num))
  have ht : summit/2 ≤ G.trialGain e := prize_trial he
  have hh := joint_price (G.apart e) he h
  rw [W]
  have heq : prize = (summit-31.5)/2 := rfl
  unfold up l r at *
  linarith only [ht,hh,(abs_le.mp h₃).1,heq]

end Net
end Lattice
end Plaquette
