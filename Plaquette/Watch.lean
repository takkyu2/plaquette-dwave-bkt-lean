module

public import Plaquette.DimerResult
public import Plaquette.MeanPair
public import Plaquette.StripBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Time window with a reserved empty arc and uniform cost per scaled inverse temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


structure Window (N m : ℕ) (δ β : ℝ) : Prop where
  mesh : Optic.Mesh m δ
  many : 0 < N
  fit : 80*N+4176 ≤ β/Optic.unit m δ
  upper : β/Optic.unit m δ ≤ 160*N

theorem window_exists (hm : Optic.Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hc : Light.Aurora.start n d ≤ β*g^2) : ∃ N, Window N m δ β := by
  obtain ⟨K,hr⟩ := Sheet.fits_exists (ArrayData.warm_clock hm hg hi hc)
  have hh := hr.many
  have hh' : 200 ≤ (K:ℝ) := by exact_mod_cast hh
  refine ⟨K-64,hm,by omega,?_,?_⟩
  · rw [Nat.cast_sub (by omega : 64 ≤ K)]
    norm_num
    linarith only [hr.left]
  rw [Nat.cast_sub (by omega : 64 ≤ K)]
  norm_num
  linarith only [hr.right,hh']

namespace Window
variable (w : Window N m δ β)
include w

theorem le : 80*N ≤ β/Optic.unit m δ := by linarith only [w.fit]
theorem npos : 0 < (N:ℝ) := by exact_mod_cast w.many
theorem total : β ≤ 160*N*Optic.unit m δ := (div_le_iff₀ w.mesh.upos).mp w.upper

theorem price (S : Solid n) (hg : 0 < g) :
    β*g^2 * toll S.l m N δ S.ξ S.ζ g ≤ 1 := by
  have hn : 0 ≤ toll S.l m N δ S.ξ S.ζ g := by unfold toll; positivity
  have h := toll_price S.l w.mesh w.many hg S.complement S.off
  have hj : 1 ≤ (rates S.l).J := by linarith only [(rates S.l).scale.1]
  have ht := w.mesh.upos
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w.total
    (sq_nonneg g)) hn
  have hq := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ 160*N*Optic.unit m δ*g^2*toll S.l m N δ S.ξ S.ζ g by positivity)
  linarith only [h,hh,hq]

theorem contact (hg : 0 < g) (hi : g ≤ 1/10^1000) :
    β*g^2 * (4*(m:ℝ))^6 ≤ (1/10^20)*N := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w.total
    (sq_nonneg g)) (by positivity : 0 ≤ (4*(m:ℝ))^6)).trans ?_
  rw [Optic.unit,w.mesh.span_eq]
  have ht : 160*(10^20/80:ℝ)*g^2*(4*(m:ℝ))^6 ≤ 1/10^20 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le
      (ArrayData.relax_more hi) 2) (by norm_num)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left w.mesh.small (by norm_num : (0:ℝ) ≤ 4)) 6)
      (by positivity) (by norm_num)).trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) N)]

end Window

end Fold


end Dimer
end Mol
end Plaquette
