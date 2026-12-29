module

public import Plaquette.PairWard
public import Plaquette.Casimir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Uniform sum rule under arbitrary real planar smearing, including changing signs. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

open Time.Band
namespace Sheet


theorem diag_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid 2 d) : |mixD hd hn g β x x| ≤ 25.3*g^2 := by
  have he := (network hd hn).casimir_mean g β (atCell 64 x) (at_inj x) (fun _ _ => rfl)
  rw [actual] at he
  change transverseCorr g β x x ≤ 0.129 at he
  change |distribution 2 d 64 g β (double (generator 2 d 64 g) (localTest hd hn g x))| ≤ _
  rw [abs_of_nonneg (double_pos hd hn g hb x)]
  linarith only [test_price_dim hd hn hg hi hb hc x,mul_le_mul_of_nonneg_left he (sq_nonneg g),
    sq_nonneg g]

theorem row_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid 2 d) : ∑ y, |mixD hd hn g β x y| ≤ 29*g^2 := by
  have he (y : Grid 2 d) : |mixD hd hn g β x y| = offD hd hn g β x y +
      if x = y then |mixD hd hn g β x x| else 0 := by
    by_cases h : x = y <;> simp [offD,h]
  rw [sum_congr rfl fun y _ => he y]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  linarith only [diag_price hd hn hg hi hb hc x,off_total hd hn hg hi hb hc x,sq_nonneg g]

theorem schur_sum {ι : Type} [Fintype ι] {K : ι → ι → ℝ} {u : ℝ} (w : ι → ℝ)
    (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, |K i j| ≤ u) :
    formOf K w ≤ u * ∑ i, w i ^ 2 := by
  have hk (i j : ι) : w i*w j*K i j ≤ (w i ^2 * |K i j| + w j ^2 * |K j i|)/2 := by
    rw [hs j i]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    have he := sq_nonneg (|w i| - |w j|)
    rw [sub_sq,sq_abs,sq_abs] at he
    linarith only [mul_nonneg he (abs_nonneg (K i j))]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hk i j).trans ?_
  simp only [← Finset.sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => w j ^ 2 * |K j i|)]
  simp only [← Finset.mul_sum]
  rw [← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm u,Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)

def power {ι : Type} [Fintype ι] (w : ι → ℝ) := ∑ i, w i ^ 2

theorem smoothed (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (v : Grid 2 d → ℝ) :
    cost hd hn g β v ≤ g^2 * (29 * power v) := by
  have hk := schur_sum v (mixD_swap hd hn g β) (row_price hd hn hg hi hb hc)
  rw [show g^2 * (29 * power v) = 29*g^2 * ∑ x, v x ^ 2 by unfold power; ring]
  refine le_trans (le_of_eq ?_) hk
  simp only [cost,probes,mix,double,lie_last,lie_first,lie_smul,lie_scale,map_sum,map_smul,
    smul_eq_mul,formOf,mixD,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem filtered (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 20000 ≤ β)
    (hc : 1/200 ≤ β*g^2) {w v : Grid 2 d → ℝ} {e t : ℝ}
    (hw : Admits w e) (ht : 0 ≤ t) (hs : e * power v ≤ t^2) :
    cross hd hn g β w v ≤ 0.051 * t := by
  let c := cross hd hn g β w v
  have hh (r : ℝ) : 4*r*c ≤ r^2*(29*power v)+0.000358*e :=
    quantum_inequality hd hn he hg hi hb hw
      (smoothed hd hn hg hi (by linarith only [hb]) hc v) r
  have hp : 0 ≤ power v := sum_nonneg fun _ _ => sq_nonneg _
  rcases hp.eq_or_lt with hp|hp
  · by_contra! h
    have hd' : 0 < c := (by positivity : 0 ≤ 0.051*t).trans_lt h
    have h₁ := hh ((e+1)/c)
    rw [← hp,mul_zero,mul_zero,zero_add] at h₁
    field_simp at h₁
    linarith only [h₁,hw.nonneg]
  have h₁ := hh (2*c/(29*power v))
  field_simp at h₁
  apply le_of_sq_le_sq _ (by positivity)
  change c^2 ≤ _
  linarith only [h₁,hs,sq_nonneg t]

end Sheet

end Crystal
end Plaquette
