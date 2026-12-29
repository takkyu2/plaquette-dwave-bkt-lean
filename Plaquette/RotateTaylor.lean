module

public import Plaquette.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The third-order remainder of the interpolated Hamiltonian, before division by g². -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {S B : Sq κ} {g c : ℝ}

theorem one (hg : 0 ≤ g) (h : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S B)‖ ≤ c) :
    ‖rot S g B - B‖ ≤ c * g := by
  have hh := segment_bound hg (rot_deriv S B) (fun t h₁ h₂ => h _ ⟨h₁,h₂⟩)
  rwa [rot_zero] at hh

theorem two (hg : 0 ≤ g) (h : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S (lie S B))‖ ≤ c) :
    ‖rot S g B - B - g • lie S B‖ ≤ c * g^2 := by
  have hd (t : ℝ) : HasDerivAt (fun s => rot S s B - B - s • lie S B)
      (rot S t (lie S B) - lie S B) t := by
    simpa only [one_smul] using ((rot_deriv S B t).sub_const B).fun_sub
      ((hasDerivAt_id' t).smul_const (lie S B))
  have hn := (norm_nonneg _).trans (h 0 ⟨le_rfl,hg⟩)
  have ht := segment_bound hg hd (fun _ h₁ h₂ =>
    (one h₁ fun _ hu => h _ ⟨hu.1,hu.2.trans h₂⟩).trans (mul_le_mul_of_nonneg_left h₂ hn))
  rw [rot_zero,sub_self,zero_smul,sub_zero,sub_zero,mul_assoc,← sq] at ht
  exact ht

theorem three (hg : 0 ≤ g)
    (h : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S (lie S (lie S B)))‖ ≤ c) :
    ‖rot S g B - B - g • lie S B - (g^2/2) • lie S (lie S B)‖ ≤ c * g^3 := by
  have hd (t : ℝ) : HasDerivAt
      (fun s => rot S s B - B - s • lie S B - (s^2/2) • lie S (lie S B))
      (rot S t (lie S B) - lie S B - t • lie S (lie S B)) t := by
    have he : HasDerivAt (fun x : ℝ => x^2 / 2) t t := by
      have hh := ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2
      simp only [one_mul,mul_one,add_self_div_two] at hh
      simpa only [sq] using hh
    simpa only [one_smul] using (((rot_deriv S B t).sub_const B).fun_sub
      ((hasDerivAt_id' t).smul_const (lie S B))).fun_sub (he.smul_const (lie S (lie S B)))
  have hn := (norm_nonneg _).trans (h 0 ⟨le_rfl,hg⟩)
  have ht := segment_bound hg hd (fun _ h₁ h₂ =>
    (two h₁ fun _ hu => h _ ⟨hu.1,hu.2.trans h₂⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) hn))
  rw [rot_zero,sub_self,zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,zero_smul,sub_zero,sub_zero,mul_assoc,← pow_succ] at ht
  exact ht

def approx2 (S H T V : Sq κ) (g : ℝ) :=
  H + g • (T + lie S H) + g^2 • (V + lie S (T + (1/2:ℝ) • lie S H))

theorem expansion {T V : Sq κ} {u v : ℝ} (hg : 0 ≤ g)
    (hh : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S (lie S (lie S B)))‖ ≤ c)
    (ht : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S (lie S T))‖ ≤ u)
    (hv : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S V)‖ ≤ v) :
    ‖rot S g (B + g • T + g^2 • V) - approx2 S B T V g‖ ≤
      (c+u+v)*g^3 := by
  have hw : ‖g • (rot S g T - T - g • lie S T)‖ ≤ u * g^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left (two hg ht) hg).trans_eq (by ring)
  have hx : ‖g^2 • (rot S g V - V)‖ ≤ v * g^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (one hg hv) (sq_nonneg _)).trans_eq (by ring)
  have he := plus_cap (plus_cap (three hg hh) hw) hx
  simp only [rot_add,rot_scale,approx2,lie_add,lie_smul,add_mul]
  refine le_trans (le_of_eq ?_) he
  congr 1
  module

variable {E : Type} [Fintype E] [DecidableEq E]
  {Z : E → Sq κ} {U : Finset E} {J M : ℝ} {d : ℕ}

def thirdCost (d : ℕ) (J M : ℝ) : ℝ :=
  3*(2*J*↑(d+d+d)*(2*J*↑(d+d)*(2*J*d*M))) + 3*(2*J*↑(d+d)*(2*J*d*M)) +
    3*(2*J*d*M)

theorem extensive {T V : Sq κ} (hg : 0 ≤ g) (h : Radius Z d J)
    (hs : 48*J*(d:ℝ)*g ≤ 1) (hh : Ext Z d B M) (ht : Ext Z d T M) (hv : Ext Z d V M) :
    ‖rot (∑ i, Z i) g (B + g • T + g^2 • V) - approx2 (∑ i, Z i) B T V g‖ ≤
      thirdCost d J M * g^3 :=
  expansion hg ((((hh.next h).next h).next h).uniform h (by omega) hs)
    (((ht.next h).next h).uniform h (by omega) hs)
    ((hv.next h).uniform h (by omega) hs)

end Beads
end Plaquette
